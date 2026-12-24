# Shorter Merkle paths by tolerating collisions and sorting

A hash-based proof commits to a long table with a Merkle tree, and then opens a few random positions. Each opening comes with its *path*, a sibling digest for each level. In the proofs that we size here, paths take 11 to 50% of the bytes. A sibling has 256 bits so that finding a collision costs about $2^{128}$ hash calls. Does a proof need that much?

Some do not. Suppose that a proof system stays sound when the prover is bound only to a *set* of entries, a quarter larger than the honest table or even twice as large. Then its tree can tolerate a great many collisions, and the order of the leaves no longer matters. We build such a tree, in which the average sibling costs 192 to 213 bits, and prove the resulting argument sound in the random-oracle model, against classical attackers (Theorem 1) and quantum ones (Theorem 2).

We estimate that the tree takes 470 to 890 bytes off a proof, for witnesses of $2^{18}$ to $2^{24.6}$ bits. For a statement large enough to verify another hash-based proof, the proof has about 40 kB and the saving is 1.3 to 2.3%. It reaches a tenth only for statements about a hundred times smaller, whose proofs have 7 or 8 kB.

## Three savings

**Tolerate collisions.** Picture a level with a million nodes. A collision there lets a cheating prover hang two subtrees under one node, and later open whichever suits it. But each of those subtrees holds only a millionth of the leaves. The prover is still bound to a set of entries, and the set has grown by one part in a million.

With 236-bit digests, $2^{128}$ calls find about half a million collisions, which enlarge the set by at most half. If the proof system can bear that, this level needs 236 bits and not 256. In general a level with $n_j$ nodes saves about $\log_2n_j$ bits, so the saving is greatest near the leaves.

**Sort each level.** A set has no order. If every leaf names its own position, the prover may pair up nodes however it likes. So let it sort each level's digests and pair neighbors. Here is a level of eight 8-bit digests:

```math
(23,\ 41),\qquad(90,\ 118),\qquad(131,\ 170),\qquad(209,\ 230).
```

A verifier that has computed 90 needs only to be told "+28". Gaps between eight sorted digests are about an eighth of the range, and so about three bits shorter than a digest. The sign and the variable length take back about 2.5 bits, so this little level gains almost nothing. But a million digests have gaps that are 20 bits shorter, for the same overhead. Sorting saves nearly $\log_2n_j$ a second time.

**Make the upper nodes slow.** Neither idea helps much near the top of the tree, where there are few nodes. But few nodes are cheap to compute, so we can afford to make each one cost $W_j$ calls. An attacker then obtains $W_j$ times fewer digests, and so $W_j^2$ times fewer collisions. That takes another $2\log_2W_j$ bits off the digest.

For a tree of about 30 million leaves, opened in six places, the three steps bring the average sibling from 256 bits to 242, then 231, then 210.

Each step builds on earlier work. Chiesa and Yogev shorten the digests of [Micali's argument](https://eprint.iacr.org/2021/188), and build [asymptotically smaller arguments](https://eprint.iacr.org/2021/281), by counting an attacker's collisions and inversions instead of ruling them out. Our classical proof counts the same two things. The second paper also pairs a weakly binding tree, cut off at a cap, with a stronger notion of soundness, as we do. Both papers keep digests of more than $2\log_2t$ bits against $t$ calls, and so more than 256 at $t=2^{128}$. [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) build trees from hashes that resist only multicollisions. [Buldas, Laud and Lipmaa](https://eprint.iacr.org/2000/027) compress the sorted search keys along a path, in their Section 7.2. And [Knudsen](https://doi.org/10.6633/ijns.200601.2%281%29.06) (2006) shortens a digest by searching for one with a fixed prefix, which is one of our two ways to slow a node; [Baldimtsi, Chalkias, Chatzigiannis and Kelkar](https://eprint.iacr.org/2022/1581) develop that trade for many primitives.

## What it saves, and what it costs

We size the tree inside [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md), a proof system that opens very few positions of a very long code. Proposition 3, in Section G, shows that this system tolerates sets. The table gives our [estimates](../../code/sets/short-digest-merkle-trees/params.out) of mean proof size when the prover has a *budget* of $2^{32}$ hash calls, or 40 s of BLAKE3 on one core.

| Witness bits | Bits per sibling | Bytes with a 256-bit tree | Bytes with this tree | Saving |
| --- | --- | --- | --- | --- |
| $2^{24.6}$ | 213 | 44,970 | 44,407 | 1.3% |
| $2^{20}$ | 210 | 12,138 | 11,672 | 3.8% |
| $2^{18}$ | 210 | 8,306 | 7,603 | 8.5% |

Section G adds budgets of $2^{38}$ and $2^{44}$, at which the savings are 2.2 and 2.3% in the first row, and 9.3 and 10.5% in the last.

The natural use of such a proof is as a *final proof*, the one that goes in a block and is not merged again. It then has to *wrap* an inner proof, that is, prove that it verifies. The first row is the size for that: a verifier that computes about 2,500 hash compressions needs $2^{24.6}$ bits for its hashing alone, at one witness bit per AND gate. At that size, we estimate that folding the codeword over several rounds does better, even with ordinary trees, and [Tachyon's](../../01-tachyon.md) proof of a merged block takes [17.7 kB](../../code/shared/tachyon-sizes). The other two rows are shorter than that, but $2^{18}$ bits hold only 25 compressions. So the tree pays best under a proof system that commits to fewer bits than its circuits have gates, as [the tower of Keccak layers](../recursion/keccak-layer-tower.md) does.

Across all these sizes and budgets, sorting costs the prover up to 19 GB of memory, and slow nodes cost the verifier up to $2^{21.5}$ calls, or about 30 ms. For the smallest witness, *fast nodes* of one call each keep about half of the saving, and the verifier then makes at most 140 calls for the tree.

The theorems are for final proofs only. Their extractors read the prover's oracle calls, and a hash computed inside a circuit is not among them, so they do not cover a proof that is itself verified inside another. Leaves and challenges need a hash with a chaining state of at least 512 bits, such as SHAKE256, where BLAKE3 has 256 (Section B). The tree does not hide its leaves. And its digests, of 184 to 240 bits, are sized for $2^{128}$ classical calls with no margin beyond that. On their own they are not 128-bit collision resistant.

One might hope to send fewer siblings as well as shorter ones, by wiring the hash calls into a cleverer graph than a tree. Theorem 3, in Section E, limits what any fixed graph can do with whole digests. With the parameters of the last row, some opening needs at least 77 digests, where the tree sends 129 on average. Theorem 5, in the same section, bounds the mean number of digests read, under a hypothesis on the scheme. Section F gives similar limits for seed trees and hash chains. And the use of sets is not peculiar to our proof system: Theorem 4, in Section H, shows that a round of the usual proximity test, with a scalar challenge, tolerates them too.

## A. Protocols over sets and the security game

We first say what the tree asks of a proof system. It must be an interactive oracle proof in which each oracle is a set of points instead of a table. A *point* is a pair $(x,v)$ of a position and a column, the table's entries at that position. We write it injectively as a $w$-bit string, with $w\ge 64$.

**Definition 1 (set protocol).** A statement $\mathsf{st}$ is followed by rounds $i=1,\ldots,R$. In round $i$ the prover sends a string $\mu_i$ and, in rounds fixed in advance, sets of points. Then a uniform challenge $\rho_i$ is drawn. A last string $`\mu_{R+1}`$ ends the transcript. Call the sets $S_1,\ldots,S_J$. Each string lists *answers* $(\kappa,x,v)$ about sets already sent. The verifier accepts if every answer has $`(x,v)\in S_{\kappa}`$, and a predicate of $\mathsf{st}$, the strings and the challenges holds.

The honest $`S_{\kappa}`$ has one point for each position in a domain of size $n^{(\kappa)}$. A cheater's set is arbitrary: it may omit or repeat positions, and have any size. Where a position repeats, the cheater can choose its answer after it sees the query. That is why the answers are part of the strings, and so enter every later challenge.

Soundness is stated round by round, with an error that may depend on the sets.

**Definition 2 (round errors against sets).** For each round $i$ there is a predicate $`\mathrm{Bad}_i(\mathsf{pre},\mathbf{S},\rho_i)`$, where $\mathsf{pre}=(\mathsf{st},\mu_1,\rho_1,\ldots,\mu_i)$ is the transcript so far and $\mathbf{S}$ is the tuple of sets sent so far. There is an extractor $\mathcal{E}$ that reads a whole transcript with its sets. On every accepted transcript in which no $`\mathrm{Bad}_i`$ holds, $\mathcal{E}$ outputs a witness for $\mathsf{st}$. The *round error* is $`\varepsilon_i(\mathsf{pre},\mathbf{S})=\Pr_{\rho}[\mathrm{Bad}_i(\mathsf{pre},\mathbf{S},\rho)]`$. Given a *slack* $Y_0$, a tuple of sets is *admissible* if

```math
\sum_{\kappa}\max\big(0,\ |S_{\kappa}|/n^{(\kappa)}-1\big)\le Y_0.
```

With one set and $Y_0=1/2$, for example, admissible means at most half again the honest size. The round errors need to be small only for admissible tuples. Keeping the sets admissible is the tree's job.

**The game.** The non-interactive argument of Section B uses a random oracle $G$, with independent uniform outputs on distinct inputs. The set protocol and its relation do not call $G$. An adversary with access to $G$ outputs a statement and a proof, and then the verifier runs. The extractor reads the log of their calls. The *knowledge error* is the probability that the verifier accepts and the extractor's output is not a witness.

We let $t$ bound the distinct calls of the adversary and the verifier together, including any precomputation and any honest trees that the adversary uses. It is convenient to write $t=\tau 2^{128}$.

## B. Construction

### The tree

**Parameters.** A tree has levels $j=0,\ldots,h$, numbered from the top. Level $j$ has $n_j=n_02^j$ nodes, so there are $n_0$ roots and $n=n_h$ leaves. Each level has three integer parameters: $\sigma_j$ digest bits, $c_j\ge 1$ calls per evaluation, and $b_j\ge 0$ *zero bits*, with $b_h=0$. When there are several trees, $\lambda=(\kappa,j)$ names level $j$ of tree $\kappa$, and $\Lambda$ is the set of all levels.

The last two parameters are the two ways to slow a node. Its hash can be a sum of $c_j$ calls, which costs no bytes, but which the verifier must repeat. Or the prover can search for a nonce that makes the hash start with $b_j$ zeros. The verifier checks that with one evaluation, but the nonce must be sent, so a digest that is $2b_j$ bits shorter comes with about $b_j$ bits of nonce. With both, a node costs $W_j=c_j2^{b_j}$ calls on average.

**Nodes.** The input of a leaf is a point. The input of an inner node at level $j$ is $z=(L,R,\nu)$: two *children* of $`\sigma_{j+1}`$ bits each, and a nonce of $b_j+7$ bits, which is absent if $b_j=0$. Each tree has a salt $s$, a fixed function of the transcript before it, such as the statement. The theorems ask nothing else of it. A short digest of the statement, under a tag of its own, also qualifies, because they hold for each way of fixing that part of $G$ in advance. An input is evaluated as

```math
\mathrm{Ev}_{\lambda}(s,z)=\bigoplus_{i=1}^{c_{\lambda}}G(\mathsf{tree},s,\lambda,i,z)\in\{0,1\}^{b_{\lambda}+\sigma_{\lambda}}.
```

The input is *valid* if the first $`b_{\lambda}`$ bits are zero. Its digest $\mathrm{dig}(z)$ is the rest, read as an integer.

**Committing.** The lowest levels may be too large to sort in memory. So fix $`0\le f<h`$, split the leaves into $2^f$ equal *blocks*, and hash them. Then, for $j=h,\ldots,1$:

1. Sort the digests of level $j$, within each block if $j>h-f$ and all together otherwise.
2. Pair the first with the second, the third with the fourth, and so on.
3. Give each pair $L\le R$ the least nonce that makes $(L,R,\nu)$ valid at level $j-1$. The parent inherits its children's block.

Write $N_j$ for the number of digests that are sorted together. It is $n_j/2^f$ or $n_j$, and must be even. The commitment is the *cap* $K$, the sorted list of the $n_0$ digests at level 0.

**Opening and checking.** An opening of a point is the list of inputs $`z_h=(x,v),z_{h-1},\ldots,z_0`$ on its way up. The verifier checks that each $z_j$ is valid at level $j$, that $`\mathrm{dig}(z_{j+1})`$ is a child of $z_j$, that $\mathrm{dig}(z_0)\in K$, and that $K$ has $n_0$ entries.

The verifier checks nothing about sorting, and the security proofs never use it. Sorting only shortens the encoding. A *positional* tree skips it: nodes are paired by position, siblings are sent whole, and the verifier also checks the side on which each child sits. That verifier accepts only proofs that ours accepts, so Theorems 1 and 2 hold for it with the same $\sigma_j,c_j,b_j$.

**Costs.** The prover makes $\sum_jn_jW_j$ calls in expectation and sorts about $2n$ digests. It stores the levels $j\le h-f$ and one block. To open $q$ positions, it rebuilds at most $q$ of the $2^f$ blocks. The verifier makes at most $\sum_j\min(q,n_j)c_j$ calls for the tree.

### The compiled argument

We compile a set protocol by Fiat–Shamir, with a proof of work of $g_i$ bits, called *grinding*, before each challenge. Each set is replaced by its cap, which becomes part of $\mu_i$. The *challenge call* of round $i$ reads the whole transcript so far:

```math
\varphi_i=(\mathsf{chal},i,\mathsf{st},\mu_1,\nu_1,\ell_1,\ldots,\mu_{i-1},\nu_{i-1},\ell_{i-1},\mu_i,\nu_i).
```

Its output is a 64-bit test value, a 256-bit *link* $\ell_i$ and the challenge $\rho_i$. The links make a prover compute the rounds in order. The call *passes* if the test value is below a fixed threshold, which has probability $2^{-g_i}$ for a real $g_i\ge 0$, and the prover takes the least nonce $\nu_i$ that passes. The challenge must be uniform in its space. A position in a domain of $n<2^{64}$ points can be read as a 320-bit integer modulo $n$. We then apply Definition 2 to the protocol whose challenges are these integers, and each round error grows by a factor of at most $1+2^{-256}$ per position.

The proof holds the strings, the nonces and one opening for each answer. The verifier recomputes the challenge calls, requires each to pass, checks the openings and evaluates the predicate.

### The wire format

Gaps and nonces are usually small but sometimes large, which suits a *Rice code*. With parameter $M=2^k$, it writes an integer's quotient by $M$ in unary, followed by its $k$ low bits.

To decode $q$ answers for one tree, the verifier climbs from the leaves, keeping a sorted list of the digests that it has computed at the current level. The proof supplies the rest:

- A header lists the places where two computed digests are each other's siblings. For $q\le 8$ and $`h<64`$ it takes 3 bits, plus 11 for each place, and for $q\le 11$ it takes 4 and 12.
- Every other computed digest gets a sign bit and the Rice code of the gap to its sibling, with parameter $M_j=2^{k_j}$. We choose it to put $N_jM_j/2^{\sigma_j}$ in $[1/2,1)$, so that it is close to the mean gap.
- Each parent's nonce is Rice coded with $M=2^{b-1}$, where $b$ is the parent's number of zero bits.
- Entries of the cap that the verifier has not computed are sent whole. The cap is not otherwise sent.
- The query positions are sent, because recomputing them needs the cap, and the cap comes from the openings.
- Each challenge nonce is Rice coded with $M$ the power of two in $[0.48,0.96)\cdot 2^{g_i}$, or with $M=1$ if there is none.

The decoder rejects a quotient above 255, which bounds the length of a proof, and a sibling outside $[0,2^{\sigma_j})$. Consensus rules may set a tighter maximum on the paths. If two queries coincide or the paths are too long, the prover moves to the next passing nonce of the query round.

Security does not depend on these choices. Any deterministic decoder with access to $G$ can be run as part of the adversary, with its calls counted in $t$, and then Theorems 1 and 2 cover it. Ours makes only calls that the verifier makes anyway. [A small implementation](../../code/sets/short-digest-merkle-trees/round_trip.py) commits, opens and decodes the paths bit by bit.

**Lemma 1 (mean size).** Let the queries be $q$ independent uniform positions. Put $e_j=n_j(1-(1-1/n_j)^q)$ and $y_j=N_jM_j/2^{\sigma_j}$. Apart from ties between digests, the expected number of siblings sent is $`2e_{j-1}-e_j`$ at level $j\ge 1$, and $n_0-e_0$ in the cap. On average, a sibling at level $j\ge 1$ takes at most

```math
\sigma_j-\log_2N_j+\Big(2+\log_2y_j+\frac{e^{N_j/2^{\sigma_j}}}{e^{y_j}-1}\Big)
```

bits, a node's nonce at most $b+1.542$, and a challenge nonce with $g_i\ge 1$ at most $g_i+1.57$.

The term in parentheses is the overhead of the gap code. For $n_0=4,5,6,7$ our choice of $M_j$ is the best one and gives $y_j=n_0/8$. With $N_j$ far below $2^{\sigma_j}$, the overheads are then 2.541, 2.474, 2.480 and 2.522 bits.

*Proof.* Every node of level $j$ has $n/n_j$ leaves below it, and the queries are independent of the tree. So the verifier computes $e_j$ nodes of that level on average. Each computed parent needs two children, and those that are not computed are sent.

Honest inputs are fresh, so the $N=N_j$ digests that are sorted together are $\lfloor 2^{\sigma}U_1\rfloor,\ldots,\lfloor 2^{\sigma}U_N\rfloor$, for independent uniform $U_i\in[0,1)$. Which ranks need a sibling depends on the queries, the deeper levels and the ranks, all of which are independent of the sorted values. The $U_i$ cut the interval into $N+1$ spacings, which are those of $N+1$ uniform points on a circle. So each is distributed as the first, and exceeds $s$ with probability $(1-s)^N\le e^{-sN}$. A gap of at least $iM$ needs a spacing above $(iM-1)/2^{\sigma}$, so the mean quotient is at most $`e^{N/2^{\sigma}}\sum_{i\ge 1}e^{-iy}`$. Add the bit that ends the quotient, the sign bit, and the $k=\sigma-\log_2N+\log_2y$ low bits.

A node's nonce has $\Pr[\nu\ge i2^{b-1}]\le e^{-i/2}$, so its mean length is at most $b+1/(e^{1/2}-1)$. For a challenge nonce the same sum gives $g_i+1+\log_2y+1/(e^y-1)$, with $y=M2^{-g_i}\in[0.48,0.96)$. The excess over $g_i$ has one minimum in that interval, and is below 1.57 at both ends. ∎

**Completeness.** Without a tighter maximum, an honest prover fails only if a quotient exceeds 255 or two of its digests at one level tie. By the proof above, each quotient does so with probability at most $e^{-122.8}$. The query nonce is the exception. If a fraction $p$ of the query tuples is usable for the tree that was built, it overflows with probability at most $e^{-122.8p}$. Distinct queries alone leave $p\ge 1-q^2/(2n)$, and then [we compute](../../code/sets/short-digest-merkle-trees/params.out) a total below $2^{-130}$ for all the parameters of Section G. That section estimates $p$ under a tighter maximum by simulation. Skipping tuples with a repeated position raises the mean length of Lemma 1 by a factor of at most $1/p$, and skipping the longest paths lowers it.

### Four rules for an implementation

The proofs treat $G$ as a random oracle, and use more of that model than an ordinary Merkle tree does. So a hash function must be fitted to the construction with some care, for generic reasons.

- **(i) Leaf and challenge calls need a chaining state of at least 512 bits,** as in SHAKE256 or TurboSHAKE256. Their inputs are long. With a 256-bit state, a birthday search finds a collision on the first part of an input with probability about $\tau^2/2$. That one collision extends to every suffix, and so can double a set. An inner call whose input does not fit one block needs the wider hash too. Grinding need not pay for the wider hash. Let the wide hash shorten all of a challenge call but its last nonce to 448 bits $d$. One narrow call on $(d,\nu_i)$, a single 64-byte block, gives the test value, and the wide hash of $(d,\nu_i)$ gives the link and the challenge. With tags that make these three independent oracles, a query to either of the last two is answered by one call to $G$, unless two prefixes share a $d$ or a $d$ is used before it is computed. Against classical calls, that has probability at most $1.5\,t^22^{-448}$. Theorem 2 covers only the challenge call of Section B, made whole.
- **(ii) $G$ must not have low degree in the counter.** $\mathrm{Ev}$ sums over the counter $i$. For a function of low algebraic degree in the bits of $i$, most of that sum cancels, and the node would not be slow.
- **(iii) Widths and depth are fixed,** and the tag, salt and level enter every call for the tree.
- **(iv) Queries name positions $x$,** never places in the tree. A cheater can fill every place with a copy of one good point.

## C. Security against classical attackers

The extractor starts from a cap and follows the log downward, collecting every point that the adversary could open. That is the set it hands to $\mathcal{E}$. The adversary has three ways to beat it. It can get a lucky challenge, as in any Fiat–Shamir proof. It can find so many collisions that the set is no longer admissible. Or it can enlarge the set *after* seeing a challenge, by finding a new input whose digest is already in the tree. Finding such an input is a *hit*.

Hits are the delicate part. The adversary can try a vast number of caps, each with its own digests to aim at, so with short digests we cannot rule hits out. But two hits on the same cap are unlikely. And a single hit adds one particular set of points, which is of use to very few of the challenge calls made so far. Once the adversary has chosen what to add, few targets are left.

### The bound

Fix a slack $Y_0>0$ and a real $\theta$ with $\theta Y_0\ge 1$. We will bound the growth of the sets by an exponential moment, and $\theta$ is its parameter. Assume that $`W_{\lambda}\le 2^{60}`$ at every level and that $|\Lambda|\le 2^{10}$. The bound uses the following quantities.

- $`\eta_{*}`$ bounds the round error after grinding, $2^{-g_i}\varepsilon_i(\mathsf{pre},\mathbf{S})$, for all $i$, all prefixes and all admissible $\mathbf{S}$.
- $`g_{*}`$ is the least $g_i$ among the rounds in which a set is sent.
- $X$ measures the collisions that $2^{128}$ calls would find at the weakest level, weighted by how much each enlarges the set. And $`\delta_{\lambda}`$ bounds the probability per call of a hit at level $\lambda$ on one cap, while the collisions stay within the slack:

```math
X=1.002\max_{\lambda}\frac{(e^{\theta/n_{\lambda}}-1)2^{255-\sigma_{\lambda}}}{W_{\lambda}^2},\qquad\delta_{\lambda}=\frac{(1+Y_0)n_{\lambda}}{W_{\lambda}2^{\sigma_{\lambda}}},\qquad\delta=\max_{\lambda}\delta_{\lambda}.
```

- $`u_{\lambda}`$ bounds the number of points that one hit can add while the set stays admissible. It is 1 at leaf levels, and $\lfloor(1+Y_0)n^{(\kappa)}\rfloor$ at the inner levels of tree $\kappa$.
- $`m_{\lambda}`$ will bound the number of challenge calls that those points could help. It is an integer with $`m_{\lambda}\log_2(m_{\lambda}/(eH))\ge wu_{\lambda}+128`$, where $`H=\max(1,2^{128}\eta_{*})`$. If $H=1$ then $`m_{\lambda}=wu_{\lambda}`$ qualifies, because $w\ge 64$.

**Theorem 1 (classical attackers).** Compile a set protocol that meets Definition 2 as in Section B, with parameters as above. Against $1\le t=\tau 2^{128}\le 2^{128}$ classical calls, the knowledge error is at most

```math
t\eta_0+\tau\frac{e^X-1}{e^{\theta Y_0}-1}+t\max_{\lambda}m_{\lambda}\delta_{\lambda}+\frac{t^3\delta^2}{6\cdot 2^{g_{*}}}+\tau 2^{-117},
```

with either of two values of $\eta_0$.

(a) One can always take $`\eta_0=\eta_{*}`$.

(b) Suppose that $X\le 2.45$, and that $`2^{-g_i}\varepsilon_i(\mathsf{pre},\mathbf{S})\le\eta\prod_{\kappa}\max(1,|S_{\kappa}|/n^{(\kappa)})^{\theta}`$ for all $i$, all prefixes and all admissible $\mathbf{S}$. Then one can take $\eta_0=(1+2^{-44})\eta$, with $`\eta_{*}=e^{\theta Y_0}\eta`$.

The extractor makes one pass over the log and runs $\mathcal{E}$.

The first four terms pay for a lucky challenge, too many collisions, one useful hit, and two hits. Section G uses part (a) with $`\eta_{*}=2^{-128.2}`$. The first term is then about $0.87\tau$, and [we compute](../../code/sets/short-digest-merkle-trees/params.py) that the whole bound is below $0.97\tau$ for each of its parameter sets.

Part (a) sizes the proof system for sets of $(1+Y_0)n$ points. Part (b) says that sizing it for $n$ points is enough, if its errors grow only polynomially with the set and $X$ is small. The reason is that a call spent on collisions is not spent on challenges, and the trade does not pay. In that case $\theta Y_0=10.5$ makes the second term at most $\tau 2^{-11}$.

The three savings can be read from $X$. For $n_j\gg\theta$, holding $X$ fixed asks for

```math
\sigma_j\approx 255-\log_2n_j-2\log_2W_j+\log_2(\theta/X).
```

Sorting removes another $\log_2n_j$ by Lemma 1. So where the terms for hits do not ask for more, a sibling costs about $257.5+\log_2(\theta/X)-2\log_2(n_jW_j)$ bits, apart from nonces. The lowest $f$ levels, which are sorted in blocks, cost $f$ bits more. Now $n_jW_j$ is just the prover's work on level $j$, so each doubling of that work saves two bits per sibling. In the first row of the table in Section G, for example, $\theta/X=2.5$ and level 10 has 7,168 nodes of 9,810 calls each, about $2^{26}$ calls in all. Its digests have 217 bits, and its siblings cost about 207.

### Four lemmas

Time $T=1,\ldots,t$ counts distinct calls, and $`\mathcal{F}_T`$ is the history up to $T$. An evaluation $(s,\lambda,z)$ *completes* at the last of its $`c_{\lambda}`$ calls. That call is fresh, so $\mathrm{Ev}$ is uniform given $`\mathcal{F}_{T-1}`$: the adversary learns nothing about a node until it has paid in full. The *charge* $\chi_T$ is $`c_{\lambda}`$ for a completion, 1 for a challenge call, and 0 otherwise. It is known before the answer, and $\sum_T\chi_T\le t$ because no call is charged twice.

Let $`C_{\lambda}(T)`$ count the valid completions at level $\lambda$ whose digest equals that of an earlier valid completion with the same salt and level. This is Chiesa and Yogev's collision score, and our hits correspond to their inversions. Weighting each collision by its share of the tree gives the *mass*

```math
Y_T=\sum_{\lambda}C_{\lambda}(T)/n_{\lambda}.
```

We write $Y_T^{(\kappa)}$ for the part that comes from tree $\kappa$.

Here is the extractor's descent from a cap $K$, under its salt, at time $T$. Start with $A_0=K$. Let $E_j$ be the valid completed inputs of level $j$ whose digest lies in $A_j$, and let $`A_{j+1}`$ be their children. The set of the cap is $S(K,T)=E_h$. A hit on $K$ at time $T$ is a valid completion with that salt, at some level $j$, whose digest lies in $A_j(K,T-1)$. By induction on $j$, no $A_j$ or $E_j$ changes except at a hit.

The first lemma says that the mass bounds the growth of every set at once. The growth at different levels adds, and does not multiply.

**Lemma 2 (mass).** At all times, every cap $K$ of $n_0$ entries for tree $\kappa$ has $|A_j|\le n_j(1+Y_T^{(\kappa)})$ and $|S(K,T)|\le n(1+Y_T^{(\kappa)})$.

*Proof.* Each digest in $A_j$ has at most one first preimage, and every other member of $E_j$ is counted by $C_j$. So $|E_j|\le|A_j|+C_j$. Also $`|A_{j+1}|\le 2|E_j|`$. Dividing by $n_j$ gives $`|E_j|/n_j\le 1+\sum_{i\le j}C_i/n_i`$, by induction from $|A_0|\le n_0$. ∎

The second bounds the mass. Collisions grow with the square of the calls spent on a level, so spreading calls over several levels does not help the adversary. That is why $X$ is a maximum over the levels and not a sum.

**Lemma 3 (moment).** Let $t\le 2^{128}$, and let $\tau_T2^{128}$ be the number of calls for the trees up to time $T$. There are a nonnegative martingale $Z_T$ with $Z_0=1$, and decreasing events $`\mathcal{V}_T\in\mathcal{F}_T`$ with $`\Pr[\neg\mathcal{V}_t]\le 2^{-2900}`$, such that on $`\mathcal{V}_T`$

```math
e^{\theta Y_T}\le Z_T\exp\big(X\min(\tau_T,\ \tau_T^2+2^{-46})\big).
```

Also $\Pr[Y_t>Y_0]\le\tau(e^X-1)/(e^{\theta Y_0}-1)+2^{-2899}$.

*Proof.* We first show that not many more evaluations are valid than expected. Let $`Q_{\lambda}`$ count the completions at level $\lambda$ over all salts, and $`V_{\lambda}`$ the valid ones. With $\gamma=2^{-10}$, the quantity $`\exp(\gamma V_{\lambda}-(e^{\gamma}-1)2^{-b}Q_{\lambda})`$ is a supermartingale, since $1+x\le e^x$. By the maximal inequality, it ever exceeds $e^{2^{11}}$ with probability at most $e^{-2^{11}}$. Let $`\mathcal{V}_T`$ say that this has not happened at any level by time $T$. On that event, $`V_{\lambda}\le 1.001\cdot 2^{-b}Q_{\lambda}+2^{21}`$ at all times so far.

Let $p_T$ be the conditional probability that step $T$ raises some $`C_{\lambda}`$. For a completion at level $\lambda$ it is at most $`V_{\lambda}2^{-b-\sigma}`$, and otherwise it is 0. With $\lambda$ the level of step $T'$,

```math
Z_T=e^{\theta Y_T}\Big/\prod_{T'\le T}\big(1+p_{T'}(e^{\theta/n_{\lambda}}-1)\big)
```

is a martingale. If $`a_{\lambda}2^{128}`$ calls went to level $\lambda$, then $`Q_{\lambda}\le a_{\lambda}2^{128}/c_{\lambda}`$. So on $`\mathcal{V}_T`$ that level contributes to the logarithm of the product at most

```math
(e^{\theta/n_{\lambda}}-1)2^{-b-\sigma}\big(1.001\cdot 2^{-b}Q_{\lambda}^2/2+2^{21}Q_{\lambda}\big)\le\frac{X}{1.002}\big(1.001a_{\lambda}^2+2^{-46}a_{\lambda}\big).
```

Summing over $\lambda$ gives the first claim, since $`\sum a_{\lambda}=\tau_T\le 1`$ and $`\sum a_{\lambda}^2\le\tau_T^2`$.

It follows that $`\mathbb{E}[(e^{\theta Y_t}-1)1_{\mathcal{V}_t}]\le e^{X\tau}-1+2^{-2900}`$, and $e^{X\tau}-1\le\tau(e^X-1)$ by convexity. Markov's inequality and $e^{\theta Y_0}-1\ge 1$ give the second claim. ∎

The third lemma handles two hits. An event at time $T$ creates a target, and two later events strike it.

**Lemma 4 (three steps).** Let events $`B_T\in\mathcal{F}_T`$ have $`\Pr[B_T\mid\mathcal{F}_{T-1}]\le\alpha_T\chi_T`$. For $`T<T'`$, let events $`B_{T,T'}\in\mathcal{F}_{T'}`$ have $`\Pr[B_{T,T'}\mid\mathcal{F}_{T'-1}]\le\beta_T\chi_{T'}`$. Suppose that $\alpha_T$ and $\beta_T$ are $`\mathcal{F}_{T-1}`$-measurable, with $\alpha_T\beta_T^2\le\Omega$. Then the probability that $B_T$, $`B_{T,T_1}`$ and $`B_{T,T_2}`$ all occur, for some $`T<T_1<T_2`$, is at most $\Omega t^3/6$.

*Proof.* Let $`r_T=t-\sum_{T'\le T}\chi_{T'}\ge 0`$ be the charge that remains. It is $`\mathcal{F}_{T-1}`$-measurable, and bounds the sum of all later charges. Given $`\mathcal{F}_{T_1}`$, the expected number of times $T_2$ is at most $`\beta_Tr_{T_1}`$. Given $`\mathcal{F}_T`$, the expected number of pairs $(T_1,T_2)$ is therefore at most $`\beta_T^2\,\mathbb{E}\sum_{T_1>T}\chi_{T_1}r_{T_1}\le\beta_T^2r_T^2/2`$, by comparing the sum with $`\int_0^{r_T}r\,dr`$. In the same way, the expected number of triples is at most $`\Omega\,\mathbb{E}\sum_T\chi_Tr_T^2/2\le\Omega t^3/6`$. ∎

The last lemma is the trade in part (b). Spending a fraction $v$ of the calls on collisions raises the round error by a factor of up to about $e^{Xv^2}$ on average, but leaves only a fraction $1-v$ for challenges.

**Lemma 5 (collisions do not pay).** For $0\le v\le 1$, $(1-v)e^{2.45v^2}\le 1$.

*Proof.* The function $`F(v)=-\ln(1-v)/v^2=1/v+\sum_{i\ge 0}v^i/(i+2)`$ is convex on $(0,1)$. At $v_0=0.715$ it has $F>2.4554$ and $`|F'|<0.0049`$, so $F>2.4505$ everywhere. ∎

### Proof of Theorem 1

*Proof.* A challenge call $\varphi$ of round $i$ determines the inputs of its predecessors $`\varphi_1,\ldots,\varphi_{i-1}`$. Call it *linked* if its caps have the right sizes, and its predecessors were all made earlier, passed, and gave the links that it lists. Then its prefix $\mathsf{pre}(\varphi)$, its caps and its salts are known before its answer. A call made before its immediate predecessor guesses that link with probability $2^{-256}$. So, except with probability $t2^{-256}$, every challenge call of an accepted proof is linked.

For a linked $\varphi$, let $\mathbf{S}(\varphi,T)$ be the tuple of the sets of its caps at time $T$. Say that $\varphi$ *flips* for a tuple $\mathbf{S}$ if $\mathbf{S}$ is admissible, $\varphi$ passes, and $`\mathrm{Bad}_i(\mathsf{pre}(\varphi),\mathbf{S},\rho_i)`$ holds. If $\mathbf{S}$ is known before the answer, this has conditional probability at most $`\eta_{*}`$.

The extractor runs $\mathcal{E}$ with the final sets $S(K,t)$. Suppose that the verifier accepts, that $Y_t\le Y_0$ and $`\mathcal{V}_t`$ hold, and that extraction fails. The verifier's calls are in the log, so every answer lies in its final set, and the set protocol accepts. The sets are admissible by Lemma 2. So by Definition 2 some linked $\varphi$, made at a time $T$, flips for $\mathbf{S}(\varphi,t)$. We distinguish three cases, by the hits on the caps of $\varphi$ after time $T$.

*Case 0: the sets have not changed, so $\mathbf{S}(\varphi,t)=\mathbf{S}(\varphi,T)$.* A union bound gives $`t\eta_{*}`$, which is the first term in part (a).

For part (b), Lemma 2 bounds the probability of a flip at time $T$ by $`\eta e^{\theta Y_{T-1}}`$. Let $\xi_T$ be $`e^{2.45(\tau_{T-1}^2+2^{-46})}`$ at challenge calls and 0 elsewhere, which is $`\mathcal{F}_{T-1}`$-measurable. By Lemma 3 the case has probability at most

```math
\eta\,\mathbb{E}\sum_T\xi_TZ_{T-1}=\eta\,\mathbb{E}\Big[Z_t\sum_T\xi_T\Big].
```

If the trees take a fraction $v$ of the $t$ calls, so that $\tau_t=\tau v$, then there are at most $t(1-v)$ challenge calls. By Lemma 5, $\sum\xi_T\le t(1-v)e^{2.45v^2}(1+2^{-44})\le t(1+2^{-44})$ on every run. And $\mathbb{E}Z_t=1$.

*Case 1: there is one later hit, and it adds points.* We first show that no set of points helps many challenge calls. Fix a tree $\kappa$ and a nonempty set $U$ of points. Let $I(\kappa,U)$ be the linked calls that flip for the tuple they had when they were made, with $U$ added to set $\kappa$. Each call joins it with conditional probability at most $`\eta_{*}`$, so

```math
\Pr\big[|I(\kappa,U)|\ge m\big]\le\binom{t}{m}\eta_{*}^m\le\tau(eH/m)^m.
```

There are at most $2^{wu}$ nonempty sets of at most $u$ points. So, except with probability $|\Lambda|\tau 2^{-128}$, we have $`|I(\kappa,U)|<m_{\lambda}`$ for every level $\lambda=(\kappa,j)$ and every $U$ with $`|U|\le u_{\lambda}`$.

Now let the hit be the completion of an input $z$ at level $\lambda=(\kappa,j)$ and time $T'$. Let $U(z)$ be $`\{z\}`$ for a leaf, and otherwise the points that can be reached from the children of $z$ at time $T'-1$. This involves only deeper levels, so it is known before the answer. The final tuple is $\mathbf{S}(\varphi,T)$ with $U(z)$ added. Hence $`|U(z)|\le u_{\lambda}`$, and $\varphi$ is in $I(\kappa,U(z))$ at time $T'-1$.

So $\mathrm{dig}(z)$ lies in the union of the sets $A_j(\cdot,T'-1)$ over the calls that are then in $I(\kappa,U(z))$. That union is known before the answer, and has at most $`m_{\lambda}(1+Y_0)n_{\lambda}`$ members. A completion is valid and lands in such a set with probability at most $`\chi_{T'}m_{\lambda}\delta_{\lambda}`$. Summing the charges gives the third term.

*Case 2: there are two or more later hits.* Let $`\varphi^{*}`$ be the call of the last round up to $i$ in which a set is sent, which is $\varphi$ or a predecessor. It has the caps and salts of $\varphi$, was made no later, and passed. Apply Lemma 4. The event $B_T$ is that call $T$ is a linked call of a round that sends a set, and passes; so $`\alpha=2^{-g_{*}}`$. The event $`B_{T,T'}`$ is that $`Y_{T'-1}\le Y_0`$ and step $T'$ is a hit on a cap of that call; so $\beta=\delta$ by Lemma 2. This gives the fourth term.

The second term is Lemma 3's bound for $Y_t>Y_0$. The remaining exceptions total at most $\tau 2^{-128}(1+2^{10})+2^{-2898}\le\tau 2^{-117}$. ∎

**Lean.** [The Lean files](../../lean/sets/short-digest-merkle-trees) check the counting steps. They prove Lemmas 2 and 5, that every accepted path ends in the counted set, and the binomial tail of Case 1. In an abstract game with at most $2^{600}$ pairs of salt and level, they also prove the first two terms of Theorem 1, in part (a) (`moment_page_flat`) and in part (b) (`moment_page`). For the first row of Section G's table, part (a) gives $0.871\tau+0.085\tau+2^{-2000}$ (`row1_two_terms`). The game assumes that each challenge call flips with probability at most $`\eta_{*}`$ in part (a) and $\eta e^{\theta Y}$ in part (b). The links, the hits and the assembly of the theorem are proved only here.

## D. Quantum attackers

At round errors of about $2^{-128}$, our short digests cost nothing in the quantum bound, and the reason is simple. Grover's search finds a lucky challenge of probability $2^{-128}$ in about $2^{64}$ queries, whatever the tree. The algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) (1998) finds a collision on $\sigma$-bit outputs in about $2^{\sigma/3}$ queries, which [Zhandry](https://eprint.iacr.org/2018/276) shows is optimal for a random function. That is more than $2^{64}$ once $\sigma$ exceeds 192. Counting their zero bits, our nodes have longer outputs than that. So a collision now costs more than a lucky challenge, and the proof can treat the first one as a loss.

**The game.** It is that of Section A, but the adversary queries $G$ in superposition, and inputs have bounded length. Now $t$ bounds its queries, including repeats and the decoder's calls, plus the verifier's calls. A leaf or challenge call counts as one query, whatever its length. The proof is a classical string. The extractor simulates $G$, runs the adversary and the verifier, and measures its own registers.

**Theorem 2 (quantum attackers).** Compile a set protocol that meets Definition 2 as in Section B. Let $\eta_1$ bound $2^{-g_i}\varepsilon_i(\mathsf{pre},\mathbf{S})$ for all $i$, all prefixes and all tuples with $`|S_{\kappa}|\le n^{(\kappa)}`$ for every $\kappa$. Let $`\sigma_{*}=\min_{\lambda}(\sigma_{\lambda}+b_{\lambda})`$ be the shortest output of a node, zero bits included, and let $\bar{n}\ge 2$ bound the size of every cap. Against $t$ quantum queries, the knowledge error is at most

```math
6t^2\max\big(\eta_1+t2^{-256},\ \bar{n}t2^{-\sigma_{*}}\big)+t2^{-255}.
```

The extractor answers each query to $G$ with at most $c+1$ queries to oracles that it simulates, for $`c=\max_{\lambda}c_{\lambda}`$. So, apart from running the adversary, the verifier and $\mathcal{E}$, and up to a polynomial in the lengths of inputs and outputs, its time is of order $(ct)^2$, or nearer $ct$ with [a quantum dictionary at unit cost](../quantum-proofs/logged-pcd-quantum-bound.md#time). At $c=2^{15}$, the limit of Section G, and $t=2^{62}$, these are $2^{154}$ and $2^{77}$, and a reduction that uses the witness is charged that time.

Take $\eta_1=2^{-128.2}$ and $\bar{n}\le 7$. If $`\sigma_{*}\ge 195`$, the first branch of the maximum is the larger up to $t=2^{63}$, and the nine parameter sets of Section G have $`\sigma_{*}\ge 202`$. So, if their challenge calls are made whole, their bound is the one that the theorem gives for a 256-bit tree. It reaches $1/2$ at $t=2^{62.3}$, a little short of $2^{64}$, and Section I estimates what generic attacks on the tree cost beyond that. The budgets of Section G price grinding by the narrow call of rule (i), which the theorem does not cover.

The theorem gives no credit for repeated calls $c_j$ or for tolerated collisions, and that matters at a higher level of security. Our [profile P2](../../conventions.md) has round errors of $2^{-256}$, for about $2^{128}$ quantum queries. There the theorem would need $`\sigma_{*}\ge 386`$ and longer links. A zero bit would shorten a digest by just one bit, and add one to its nonce. So of the three savings, only sorting would remain.

The proof adapts Theorem 8.6 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) give a modular treatment for ordinary trees, which bind positions and whose nodes are single oracle outputs. The tool is [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, the quantum counterpart of a log. It simulates a random function while keeping a superposition of *databases*, which are partial functions with at most one entry for each query made. Chiesa, Manohar and Spooner show that if one fresh random entry rarely changes some property of a database, then quantum queries rarely bring that property about.

**Lemma (Chiesa, Manohar and Spooner; their Proposition 5.8 and Lemmas 5.9 and 5.10).** Simulate a random function with $`\ell_{*}`$-bit outputs by the compressed oracle, and measure its database $\mathcal{D}$. Let $\mathcal{P}$ be a set of databases that does not contain the empty one. Suppose that for every database with fewer than $t$ entries and every input outside it, adding that input with a uniform value changes membership in $\mathcal{P}$ with probability at most $\iota$. Then $\Pr[\mathcal{D}\in\mathcal{P}]\le 6t^2\iota$ after $t$ queries.

*Proof of Theorem 2.* We first arrange for each evaluation to be a single entry of a database. Let $G'$ be a random function on evaluation inputs $(s,\lambda,z)$ and challenge inputs, with $`\ell_{*}\ge 256`$ output bits, enough for every use. Let $G_0$ be an independent random function. On a challenge input, define $G$ as the truncation of $G'$. Define the last call of an evaluation, $`G(\mathsf{tree},s,\lambda,c_{\lambda},z)`$, as the truncation of $G'(s,\lambda,z)$ plus the values $G_0(\mathsf{tree},s,\lambda,i,z)$ for $`i<c_{\lambda}`$. Put $G=G_0$ elsewhere. Then $G$ is a uniform random function, and $`\mathrm{Ev}_{\lambda}(s,z)`$ is the truncation of $G'(s,\lambda,z)$.

A query to $G$ takes one query to $G'$: output bits that are not wanted go to a register in uniform superposition, which the query leaves unchanged. We fix $G_0$ and average over it at the end; the extractor simulates it with a second compressed oracle. For the verifier's calls, the extractor queries $G'$ classically, once for each input, and keeps the whole answer.

*The property.* Define valid entries, $A_j$, $E_j$ and $S(K,\mathcal{D})$ as in Section C, with the entries of $\mathcal{D}$ as the completed evaluations. A challenge entry is *linked* if its caps have the right sizes, and all its predecessors are in $\mathcal{D}$, pass, and have the links that it lists. Put $\mathcal{D}$ in $\mathcal{P}$ if two valid entries share a salt, level and digest, or if some linked entry $\varphi$ of a round $i$ passes and $`\mathrm{Bad}_i(\mathsf{pre}(\varphi),\mathbf{S}(\varphi,\mathcal{D}),\rho_i)`$ holds.

*Adding an evaluation entry at level $\lambda=(\kappa,j)$.* Links, prefixes and salts do not change. So membership can change only if the new entry is valid, and its digest either repeats that of an entry at level $\lambda$ or lies in $A_j$ for the cap of some linked entry. A member of $A_j$ is a child of an entry at level $j-1$ or, for $j=0$, a member of that cap. Each entry of $\mathcal{D}$ thus names at most $\bar{n}$ digests that matter, and the probability is at most $`\bar{n}t2^{-\sigma_{*}}`$.

*Adding a challenge entry $\varphi$.* Evaluation entries and existing linked entries are untouched, so the database cannot leave $\mathcal{P}$. Let $\mathcal{D}\notin\mathcal{P}$. An old entry becomes linked only if the link of $\varphi$ equals the one that it lists, which has probability at most $t2^{-256}$ over all entries. Otherwise the database can enter $\mathcal{P}$ only through $\varphi$ itself, which must be linked, and $\mathcal{D}$ decides whether it is. There are no collisions, so the proof of Lemma 2 gives $`|S_{\kappa}|\le n^{(\kappa)}`$. Hence $\varphi$ passes and is bad with probability at most $\eta_1$.

*Conclusion.* Defer all measurements and apply the lemma, which gives the first term. It remains to see that the measured database holds the verifier's answers. The oracle in the lemma stops adding entries once a database has $t$ of them, but before each query ours has fewer, so that limit never acts. The compressed oracle then keeps one cell for each input, related to the value of $G'$ by the unitary that swaps the empty symbol with the uniform superposition. After a classical query with answer $y$, the cell is the image of $|y\rangle$ under that unitary. It is in product with everything else, has amplitude $`1-2^{-\ell_{*}}`$ on $|y\rangle$, and is touched by no later query. So $\mathcal{D}$ contains all of the verifier's answers except with probability $`2t2^{-\ell_{*}}\le t2^{-255}`$.

Suppose that it does, that the verifier accepts, and that $\mathcal{D}\notin\mathcal{P}$. Then all of the verifier's challenge calls are linked and pass, every answer lies in its set $S(K,\mathcal{D})$, and no $`\mathrm{Bad}_i`$ holds. By Definition 2, $\mathcal{E}$ outputs a witness when it is run on these sets. ∎

## E. The counting barrier

We have made siblings shorter. Could we also send fewer? Leaves that lie close together in a tree share most of their paths. So a prover might hash its leaves into many trees, each in a different order, put one more tree over their roots, and answer from whichever has the queries closest together. But twice as many trees serve at most twice as many sets of queries, and add a digest to every opening.

In a binary tree, each digest pays for one choice between left and right, so $D$ digests reach at most $2^D$ leaves. We show that much the same holds for any fixed wiring of the hash calls. If all openings are short, there can be only so many of them, and a cheater can guess which will be asked for. This section has its own notation.

### The model and the bound

A *hash graph* is a finite directed graph with an edge from each value to each hash call that absorbs it. One call is the root $r$. Some of the sources are *leaves*, and the others are public constants. The graph is fixed in advance, and every value is one indivisible digest. For a commitment with a cap, the root is the call that absorbs the cap.

A verifier is given some values, and computes others on the way to the root. For a set $R$ of non-leaves, the *boundary* $\partial R$ is the set of its in-neighbors outside $R$. These are the values needed to compute $R$, so its *cost* is $f(R)=|\partial R|$. Call $R$ *rooted* if $r\in R$ and each member has a path to $r$ inside $R$. An *opening* of a set $Q$ of leaves with $D$ digests is a rooted $R$ with $Q\subseteq\partial R$ and $f(R)=D+|Q|$.

Within the model, every way of checking leaves has this form. Let $R$ be the vertices that the verifier computes, counting the public constants as computed, and that reach $r$ through computed vertices. It must be given all of $\partial R$, and a leaf outside $\partial R$ could be changed without changing the root that it computes. But the model leaves out graphs that depend on the data, such as our sorted tree. It also leaves out pieces of digests, linear combinations of digests, and relations between digests that are found by search.

**Theorem 3 (counting barrier).** The following hold in every hash graph.

(i) If each leaf $i$ has an opening with $D_i$ digests, then $\sum_i2^{-D_i}\le 1$. Hence the mean of $D_i$ over $n$ leaves is at least $\log_2n$.

(ii) The number of sets of $q$ leaves that have an opening with at most $D$ digests is at most

```math
\Xi=\frac{2^{D+q-1}}{q}\binom{D+q-1}{q-1}.
```

(iii) Suppose that the verifier asks for a set of $q$ leaves, and that each set it may ask for has an opening with at most $D$ digests. Suppose that a cheater can make any $a\ge q$ leaves of its choice pass. Then, for any distribution of the queries that does not depend on the cheater's choice, it can pass with probability at least $\min(1,\lfloor a/q\rfloor/\Xi)$.

In the proof system of Section G, the leaves hold the columns of a Reed–Solomon code of dimension $k$, and a cheater has $a\ge k-1$. It encodes a non-witness honestly, and adds $Zf$ to the polynomial $z'$ of the last round, where $Z$ vanishes at any $k-1$ positions and $`\deg f<k`$. The values of $f$ at the points $\zeta_j$ are free and $Z(\zeta_j)\ne 0$, so some $f$ makes the claimed sum come out right. For a round error of $2^{-128.2}$ after $g$ bits of grinding, part (iii) therefore requires $\log_2\Xi-\log_2\lfloor(k-1)/q\rfloor\ge 128.2-g$. Here is the least $D$ that meets this, for the three parameter sets of Section G with $2^{18}$ witness bits.

| Budget | $q$ | $k$ | $128.2-g$ | Digests that some opening needs | Digests that the tree sends on average |
| --- | --- | --- | --- | --- | --- |
| $2^{32}$ | 6 | 108 | 99.5 | 77 | 129 |
| $2^{38}$ | 4 | 76 | 93.8 | 81 | 115 |
| $2^{44}$ | 3 | 57 | 87.5 | 80 | 104 |

The barrier is for the worst case over the queries, and counts digests rather than bits. It also depends on $q$, $k$ and $g$: with 30 queries in the first row, the 77 would drop to 26.

Why only 77, when the tree sends 129? Little is lost in the count of part (ii). [We compute](../../code/sets/short-digest-merkle-trees/barrier.py) that the first row's tree itself opens $2^{92.8}$ sets with at most 77 digests, against $\Xi=2^{104.1}$. Its own count comes to $2^{104.0}$ at 88 digests, so the difference is worth 11 of the 52. More is lost in part (iii): the leaves of those sets come in clusters, so $k-1$ well-chosen leaves contain far more than $\lfloor(k-1)/q\rfloor$ of the sets. Can any fixed graph make do with as few digests as the barrier allows?

### Proof of Theorem 3

For a binary tree, part (i) is Kraft's inequality: give the root a weight, and let each vertex split its weight between its children. In a general graph, a leaf can lie on the boundary of many unrelated sets, and enlarging a set need not raise its cost. So we will pass weight only through sets for which it always does. Call a rooted set $S$ *closed* if every rooted $S'\supsetneq S$ has $f(S')>f(S)$. We need four facts.

- **(F1)** The cost is submodular: $f(A\cup B)+f(A\cap B)\le f(A)+f(B)$. It is the coverage function $|R\cup\partial R|$ minus $|R|$.
- **(F2)** Unions of rooted sets are rooted, and any set $X$ of non-leaves that contains $r$ can be trimmed to a rooted set without raising its cost. The members of $X$ that reach $r$ inside $X$ form a rooted set $X^{\circ}$, which contains every rooted subset of $X$. Also $\partial X^{\circ}\subseteq\partial X$, since an in-neighbor of $X^{\circ}$ that lies in $X$ belongs to $X^{\circ}$.
- **(F3)** Among the cheapest rooted supersets of a rooted $R$ there is a largest, the *closure* $\bar{R}$. For if $A$ and $B$ are cheapest, then $f(A\cup B)\le 2f(A)-f((A\cap B)^{\circ})\le f(A)$. The closure is closed, $f(\bar{R})\le f(R)$, and the leaves in $\partial R$ stay in $\partial\bar{R}$.
- **(F4)** A closed $S$ that contains a rooted $R$ also contains $\bar{R}$, because $f(\bar{R}\cup S)\le f(\bar{R})+f(S)-f((\bar{R}\cap S)^{\circ})\le f(S)$.

Fix a closed set $T$, which stands for what the verifier has computed so far, and let $\mathcal{C}$ be its closed supersets. A *pair over $T$* is a minimal way to bring a vertex $x$ to the boundary. That is, it is a pair $(x,S)$ with $S\in\mathcal{C}$ and $x\in\partial S$, such that $x\notin\partial S'$ for every $S'\in\mathcal{C}$ strictly inside $S$. Its *weight* is $2^{-f(S)}$. In a complete binary tree with $`T=\{r\}`$, a vertex at depth $d\ge 1$ is paired only with the path above it, and has weight $2^{-d-1}$.

Whenever $x\in\partial S_0$ with $S_0\in\mathcal{C}$, there is a pair $(x,S')$ with $S'\subseteq S_0$: take a minimal such member of $\mathcal{C}$. As $S'$ is closed, $f(S')\le f(S_0)$.

**Lemma 6 (weights).** The pairs $(x,S)$ over $T$ in which $x$ is a leaf have total weight at most $f(T)2^{-f(T)}\le 1/2$.

*Proof.* Let each pair $(x,S')$ in which $x$ is not a leaf hand its weight to the closure of $`S'\cup\{x\}`$, which is in $`\mathcal{C}\setminus\{T\}`$. Let $U(S)$ be the set of vertices paired with $S$. We claim that every $S\ne T$ in $\mathcal{C}$ receives at least $|U(S)|2^{-f(S)}$, the weight of its own pairs. Summing over $S$, all pairs then weigh at most $f(T)2^{-f(T)}$ more than the non-leaf pairs, which is the lemma.

To prove the claim, let $V$ be the union of the members of $\mathcal{C}$ strictly inside $S$. It is rooted and contains $T$. A vertex outside $V$ lies in $\partial V$ exactly when it is on the boundary of one of those members. So $U(S)=\partial S\setminus\partial V$, which is empty if $V=S$.

Otherwise put $B=\partial V\cap S$ and $\beta=|B|$. Then $\beta\ge 1$ because $S$ is rooted. The rest of $\partial V$ lies in $\partial S$, so

```math
|U(S)|=f(S)-f(V)+\beta.
```

Each $x\in B$ is a non-leaf, and has a pair $(x,S')$ with $S'\subseteq V$. The closure of $`S'\cup\{x\}`$ lies in $S$ by (F4) and contains $x\notin V$, so it is $S$. Thus $S$ receives the weights of $\beta$ such pairs.

If $V$ is not closed, then $V\subsetneq\bar{V}\subseteq S$ forces $\bar{V}=S$. So $f(S)\le f(V)$ and $|U(S)|\le\beta$, while each of the $\beta$ pairs has $`f(S')<f(S)`$. If $V$ is closed, then $d=f(S)-f(V)\ge 1$, each of the pairs has $f(S')\le f(V)$, and $(d+\beta)2^{-d}\le\beta$. The claim holds in both cases. ∎

*Proof of Theorem 3.* Let $T_0$ be the closure of $`\{r\}`$. By (F4), it lies in every closed set.

(i) Taking the closure of its opening shows that leaf $i$ has a pair over $T_0$ of weight at least $2^{-D_i-1}$. Apply Lemma 6, and then Jensen's inequality for the mean.

(ii) We open the leaves one at a time. Put $\ell=D+q$. If $R$ opens $Q$ with at most $D$ digests, then $S=\bar{R}$ has $Q\subseteq\partial S$ and $f(S)\le\ell$. For each order $i_1,\ldots,i_q$ of $Q$, choose in turn a pair $(i_j,T_j)$ over $`T_{j-1}`$ with $T_j\subseteq S$. Every $f(T_j)$ is at most $\ell$. Give the sequence of pairs the weight $2^{-f(T_q)}\ge 2^{-\ell}$.

Now sum over all such sequences, from the last step back. Over $T_j$, the $j$ leaves already used form pairs with $T_j$ itself. So by Lemma 6, the pairs with new leaves weigh at most $(\ell-j)2^{-f(T_j)}$. All the sequences therefore weigh at most $`\frac{1}{2}\prod_{j=1}^{q-1}(\ell-j)`$. Each $Q$ supplies $q!$ of them, and dividing by $`q!\,2^{-\ell}`$ gives $\Xi$.

(iii) There are at most $\Xi$ possible sets of queries. The cheater satisfies the union of the $\lfloor a/q\rfloor$ likeliest. ∎

[Mizrahi, Koren, Rottenstreich and Cassuto](https://eprint.iacr.org/2024/1451) and [Shangguan, Yaish and Malkhi](https://eprint.iacr.org/2026/1235) treat a Merkle tree as a prefix code, to shorten the paths of popular leaves. [Tamassia and Triandopoulos](https://doi.org/10.1007/11523468_13) (2005) give a logarithmic lower bound for hash graphs. Our closed sets are known in graph algorithms as farthest minimum cuts, or important separators, and part (i) also follows from a theorem in that literature. [Baswana, Choudhary and Roditty](https://doi.org/10.1145/2897518.2897648) (2016) show that every directed graph has a subgraph of in-degree at most $2^D$ that preserves reachability from a source when any $D$ vertices fail.

To apply it, reverse our edges, take $r$ as the source, and join every leaf to a new sink. Deleting the $D$ digests of an opening of leaf $i$ makes $i$ the only way to the sink, so at most $2^D$ leaves open with $D$ digests. Hanging a complete binary tree of depth $\max_jD_j-D_i$ under each leaf $i$ then gives (i).

### A bound on the mean

Theorem 3(iii) needs every opening to be short, and so speaks of the worst query. A different cheater gives a bound on the mean. Take a Merkle tree on four leaves, whose root is the challenge and selects one half to open. The verifier reads two leaves and the digest of the other half. A cheater can invent the right half's digest, and leave the values under it undecided until the challenge is known. Half the time the verifier opens the left and never notices. The cheater only had to guess which digest would be read without being recomputed. We show that, in any fixed graph, such guessing costs at most two bits per digest read, with a further charge for the other values read.

The graph is now acyclic, and holds all the hashing of a one-message proof, challenges included. It has two kinds of vertex. *Symbols*, such as leaves, are values that the verifier never computes. *Calls* apply a random oracle, under their own tags, to whole input values. We drop public constants, and the calls that depend on no symbol. All of the prover's challenges are outputs of a set $R_0$ of calls; if it is empty, the theorem is vacuous. The verifier computes a set of calls $R\supseteq R_0$, chosen by the challenges alone. It reads $\partial R$, which consists of $D$ digests and $q$ symbols of this one prover. All its other checks form a predicate that calls no oracle. The predicate may also read a *tail*, such as a block proof, which is fixed in stages before the block's own challenges.

A cheater's guess is a *cut* of the graph. This is a pair of disjoint sets of calls, $X$ to invent and $Y\supseteq R_0$ to compute honestly, such that every member of $\partial Y$ is in $X$ or is a symbol. Those symbols lie *above* the cut, and the cheater is committed to them.

A scheme is *$`K`$-free* if, for each cut with at most $K$ symbols above it, a prover with no witness can do the following at an honest prover's cost. It fixes those symbols and the values on $X$ when they are due, without querying $Y$ early. After its challenges it chooses the other symbols and the tail, keeping the values on $X$ and recomputing the other calls, so that the predicate holds for all block challenges.

The picture is the textbook cheater against a code-based proof. It commits to slightly fewer symbols than the code's dimension, fits a convenient codeword through them later, and wins with probability about $\text{rate}^{\text{queries}}$. Whether a given scheme is free in our exact sense is open, and we have proved it for none.

**Theorem 5 (digests read).** In a $K$-free scheme with uniform challenges, for every $\theta>0$, some such prover wins a try with probability at least

```math
\mathbb{E}\big[2^{-2(D+\theta q)}\big]-2^{-\theta K}.
```

So if tries win with probability at most $2^{-s}$, because the statement is false or a witness is hard to find, then

```math
\mathbb{E}D+\frac{s\,\mathbb{E}q}{K}\ge\frac{s-1}{2}.
```

*Proof.* Give each call weight 1 and each symbol weight $\theta$. For a set $A$ of calls disjoint from $X$, let $\phi(A)$ be the weight of $\partial A\setminus X$. Comparing vertex by vertex shows that $\phi$ is submodular, as in (F1).

We sample a cut by deciding one call at a time, in a way that is related, like our closed sets, to important separators. The state is $(X,Y,\lambda)$, with $\lambda\le\phi(A)$ for all $A\supseteq Y$. It starts at $(\emptyset,R_0,0)$ and stops when $(X,Y)$ is a cut. Until then, take a call $u$ in $\partial Y\setminus X$, let $`A\supseteq Y\cup\{u\}`$ minimize $\phi$, and put $p=2^{\lambda-\phi(A)}$. With probability $p$, *compute* $u$ by moving to $`(X,Y\cup\{u\},\phi(A))`$. Otherwise *invent* it by moving to $`(X\cup\{u\},Y,\lambda-1)`$, which lowers $\phi$ by 1.

We claim that, from any state and for any $R\supseteq Y$ disjoint from $X$,

```math
\mathbb{E}\big[2^{-(\text{weight above the final cut})}\cdot\mathbf{1}(\text{the final }X\text{ misses }R)\big]\ge2^{-\Phi},\qquad\Phi=2\phi(R)-\lambda.
```

At a stop, the weight above is $\phi(Y)$, and both it and $\lambda$ are at most $\phi(R)$. Otherwise use induction on the undecided calls. If $u\in R$, computing it gives $2^{-\Phi}/p$ and has probability $p$. If $u\notin R$, inventing it gives $2\cdot2^{-\Phi}$. Computing it gives $p2^{-\Phi}$, by the claim for $R\cup A$, since submodularity gives $\phi(R\cup A)\le\phi(R)+\phi(A)-\lambda$. The claim follows from $p^2+2(1-p)\ge1$.

At the start, $\Phi=2(D+\theta q)$. The prover first samples a cut, and quits if more than $K$ symbols lie above it, which loses at most $2^{-\theta K}$. The challenges are uniform whatever the cut, and if $X$ misses $R$ then every call that the verifier computes is right. This gives the first bound. For the second, put $\theta=s/K$ and use Jensen's inequality. ∎

The same proof covers grinding. Let the verifier refuse all challenges outside a set of density $2^{-g}$, and ask of freeness only that the predicate hold inside this set. The claim holds for each $R$, and the cut is independent of the challenges. So some prover wins a try with at least $2^{-g}$ times the probability in the theorem, where the mean is now over the set. If tries win with probability at most $2^{-s-g}$, the second bound holds with these means.

For example, take 128 bits with 20 of grinding, so that $s=108$, and let the verifier always read $D$ digests and $q=30$ symbols. Then $D\ge54$ if $K=2^{15}$, and $D\ge23$ if $K=104$. Theorem 3(iii) asks something else of the cheater, but its bound can be set beside this one by putting $a=K$. [It then gives](../../code/sets/short-digest-merkle-trees/barrier.py) 35 and 30, so each bound can be the stronger. With $s=128.2-g$, $q$ and $k$ from the three rows of the table above, a $(k-1)$-free scheme needs $D$ of at least 44, 42 and 39 by Theorem 5, against the table's 77, 81 and 80.

Like Theorem 3, Theorem 5 counts digests. It gives no bound in bytes, since nothing here limits how short or compressible a digest can be. The model also leaves out, among other things, graphs that depend on the data, calls on pieces of values, values shared between provers, hashes computed in a circuit, and a second message.

[The Lean file](../../lean/sets/short-digest-merkle-trees/WeightedCut.lean) proves the claim, the recomputation of calls, and both bounds as statements about cuts, with no model of the oracle or of freeness. The hypothesis on cuts in the second bound has an instance at $s=108$ and $K=2^{15}$, a root over $2^{19}$ leaves of which the verifier opens 30 (`flat_std`).

## F. Seed trees and hash chains

Two other structures open many values with few digests. Could either take the place of a Merkle tree, and test a committed message in far fewer bits than the message has? A seed tree saves at most half. Chains gain nothing until the message is several kB long. Beyond that, their best openings grow with the square root of its length, where a tree's paths grow with the logarithm. The symbols are again local.

A *seed tree* expands one seed into $N\ge 2$ leaves, and reveals all but one of them by sending only $\log_2N$ nodes. But that opening is short because the leaves are pseudorandom. Once the values have to carry a message, most of it must be sent.

**Proposition 1 (seed trees).** Let a uniform $W$-bit message be independent of the oracle $G$, and let values $L_1,\ldots,L_M$ determine it, given $G$. Let the challenge be an independent random set $A$ of indices, which contains each with probability at least $1-1/N$. Suppose that for each $A$, a prefix-free proof $\pi_A$ determines the values $L_A$, given $G$. Then the mean length of $\pi_A$ is at least $(1-1/N)W$.

*Proof.* Write $\mathsf{H}$ for entropy, and $`L_{A,<v}`$ for the opened values before index $v$. For a fixed $A$, the mean length is at least

```math
\mathsf{H}(L_A\mid G)=\sum_{v\in A}\mathsf{H}(L_v\mid L_{A,<v},G)\ge\sum_{v\in A}\mathsf{H}(L_v\mid L_{<v},G).
```

Average over $A$, and use $`\sum_v\mathsf{H}(L_v\mid L_{<v},G)=\mathsf{H}(L\mid G)\ge W`$. ∎

This covers any number of $N$-leaf trees, each opened at all but one uniformly chosen leaf. They compress the message by a factor of at most $N/(N-1)\le 2$.

A *hash chain* absorbs symbols one at a time, as $`h_i=G(h_{i-1},\mathrm{symbol}_i)`$. One digest then opens any suffix, however long. So we might spread a codeword over several chains, and let the challenge say how much of each to open, with a fixed total. Hash-based signatures use such constant-sum challenges, as in the work of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889). The trouble here is that a cheater who makes one suffix pass is ready for every shorter one too.

**Proposition 2 (chains).** Encode a message of $s+\Delta$ symbols of $\omega$ bits, and spread the codeword over $L$ chains, each of length at least $s$. A challenge is a tuple $(s_1,\ldots,s_L)$ of nonnegative integers with sum $s$. It opens the last $s_l$ symbols of chain $l$, with one $\sigma$-bit digest per chain. Suppose that a cheater can satisfy any $s+\Delta$ positions, and no more. Then its best probability of success is at most $\binom{\Delta+L-1}{L-1}/\binom{s+L-1}{L-1}$ for uniform challenges, and at least $(\Delta/(s+\Delta))^{L-1}$ for any distribution of challenges. So an error of $2^{-\kappa}$ has two consequences.

- If $\Delta\ge s$, so that the opened symbols are at most half of the message, then $L>\kappa$. That is a digest for each bit of security.
- The opening is shorter than the message's $W=(s+\Delta)\omega$ bits only if $`W>1.88\,\kappa\sigma`$.

*Proof.* Let the suffixes that the cheater satisfies have lengths $\beta_l$, with $\sum\beta_l\le s+\Delta$. It passes exactly when every $s_l\le\beta_l$. The differences $\beta_l-s_l$ then split $\sum\beta_l-s\le\Delta$ into $L$ nonnegative parts, and counting these splits gives the upper bound.

For the lower bound, let the cheater split $s+\Delta$ into the $\beta_l$ uniformly at random. It covers any given challenge with probability

```math
\prod_{i=1}^{L-1}\frac{\Delta+i}{s+\Delta+i}\ge\Big(\frac{\Delta}{s+\Delta}\Big)^{L-1}.
```

With $\rho=1+s/\Delta$, this gives $\kappa\le(L-1)\log_2\rho$, and $\rho\le 2$ if $\Delta\ge s$. An opening shorter than the message needs $\Delta\omega>L\sigma$, so $W=\rho\Delta\omega>\kappa\sigma\rho/\log_2\rho\ge e\ln 2\cdot\kappa\sigma$. ∎

With $\kappa=128$ and $\sigma=256$, a message of up to 7.7 kB gains nothing from chains. To send only half of a longer one takes more than 4 kB of digests.

A long message can afford that. To open a fraction $1/C$ of it, take $L=2\kappa C$ chains, and let the challenge pick $\kappa$ of them uniformly and open $s/\kappa$ symbols of each. A cheater can be ready on only half of the chains, so it passes with probability at most $2^{-\kappa}$. Every chain costs a digest, picked or not, so the opening has $W/C+2\kappa\sigma C$ bits, or about $\sqrt{8\kappa\sigma W}$ at the best $C$. For our largest witness, of 3.2 MB, that is 323 kB. Other challenges can improve only the constant: the proof's bound on $\kappa$ gives $Ls>\kappa\Delta\ln 2$, so an opening with $\Delta\ge s$ has $s\omega+L\sigma>\sqrt{\kappa\sigma W}$ bits.

## G. Parameters and numbers

### The proof system tolerates sets

In [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md), the prover commits to a table whose rows should be Reed–Solomon codewords. The first challenge $c$ asks for a random combination of the rows, the *response* $z$. The *algebraic rounds* then reduce the statement to one linear claim $\langle\psi,\xi\rangle=y$. In the last round the prover sends a polynomial $z'$, and the verifier checks $z$ and $z'$ on $q$ columns. In this subsection we use that page's symbols, and make its oracle proof a set protocol by three changes.

- The domain is a set $\mathcal{X}$ of $n\ge k$ evaluation points in $F$, and $n$ need not be a power of two. A point is a pair $(x,v)\in F\times F^r$, so $w=(r+1)L$.
- In round 1 the prover sends a set $S$ of points in place of the word. The algebraic rounds are unchanged.
- The last challenge is $q$ independent uniform positions in $\mathcal{X}$, and the last string answers each with a point $(x,v)$ of $S$ at that position. The verifier accepts if the positions are distinct, $\sum_jz'(\zeta_j)=y$, and every answer is at its position and passes both checks, $`z^{(l)}(x)=\sum_ic_i^{(l)}(x)v_i`$ for all $l$ and $`z'(x)=\sum_i\tilde{\psi}_i(x)v_i`$.

**Proposition 3 (Ligero against sets).** Let $D\ge 2$, $D\mid k$, $e\le k-1$, $q\le k-1$ and $W=rkL$. Then this set protocol meets Definition 2. The error of round 1 is at most the bound $\varepsilon_1$ of that page's Theorem 1 with $|S|$ in place of $n$. The other errors are at most those of its Theorem 2: $\nu/|K|$ for the response, $2/|K|$ or $1/|K|$ for each later algebraic round, and $`\prod_{i<q}(a-i)/n`$ for the last round, where $a=2k-2+s$.

*Proof.* List $S$ in a fixed order. This is a word with $|S|$ entries, whose evaluation points may repeat or lie outside $\mathcal{X}$. Theorem 1 there allows any word, so we let $`\mathrm{Bad}_1`$ say that $c$ is bad for it. Let $E\subseteq S$ be the points that pass the first check, and $\mathrm{Pass}\subseteq E$ those that pass both. Write $`|\cdot|_x`$ for the number of distinct evaluation points.

*The extractor* counts evaluation points where that page counts columns. The outcome is far if $`|E|_x\le a`$ or $E$ has no opening. Otherwise let $E'$ hold all the points of $E$ at the first $`\min(|E|_x,2s+k)`$ of its evaluation points, and derive $`(p^{*},g^{*})`$ and the outcome from $E'$ as there.

*Lemma 2 there holds with $`|\mathrm{Pass}|_x>a`$ as its hypothesis.* Its proof uses the sizes of sets in three places. First, $`|E|_x>a\ge N+s`$, so $E$ has an opening $(p,g)$ when $c$ is not bad. Second, if $E'\ne E$ then $E'$ has $2s+k$ distinct evaluation points. For the opening $(p',g')$ of $E'$, the polynomial $`pg'_i-p'g_i`$ takes the value $`p(x)p'(x)v_i-p'(x)p(x)v_i=0`$ at each of them, and so is zero. Third, $`pz'-\sum_i\tilde{\psi}_ig_i`$ has degree at most $a$ and vanishes at the evaluation point of each member of $\mathrm{Pass}$, and so is zero.

*The algebraic rounds.* The outcome is a function of $(S,c,z)$. Define $`\mathrm{Bad}_2,\ldots,\mathrm{Bad}_{R-1}`$ from it as in the proof of Theorem 2 there. Their bounds use the outcome and nothing else about the word.

*The last round.* The set $\mathrm{Pass}$ is fixed by $S$ and the prefix. If $`|\mathrm{Pass}|_x\le a`$, let $`\mathrm{Bad}_R`$ say that the positions are distinct and are evaluation points of $\mathrm{Pass}$. At most $a$ members of $\mathcal{X}$ are, which gives the bound. Otherwise $`\mathrm{Bad}_R`$ never holds.

In an accepted transcript every answer is in $\mathrm{Pass}$, at its position, and the positions are distinct. So if no $`\mathrm{Bad}_i`$ holds, then $`|\mathrm{Pass}|_x>a`$ and Lemma 2 applies. The end of the proof of Theorem 2 then shows that the outcome is regular, and that the extracted bits are a witness. ∎

The bound $\varepsilon_1$ grows with the number of points, so for admissible sets we evaluate it at $\lfloor(1+Y_0)n\rfloor$. That is all that the set costs. Repeated positions do not slow the extractor: two columns at one $x$ in $E'$ force $p'$ and every $`g'_i`$ to vanish there, and ask nothing more. As on that page, the proof leaves out the parts of $z$ and $z'$ that the columns determine, and the decoder rebuilds them. The lengths of the parts that are sent are fixed, which keeps the degrees below $N$ and $2k-1$, as the proposition needs.

For a close variant of the protocol with whole bits of grinding, [that page's Lean files](../../lean/short-proofs/ligero-polynomial-challenges) check the round-by-round argument, in `StateRestoration.rot_r1cs_sr`. There too the prover commits to arbitrary points, and a query passes if any point at its position does.

### Sizes

[Our programs](../../code/sets/short-digest-merkle-trees/README.md) choose parameters in two steps, with $`\eta_{*}=2^{-128.2}`$ and the round errors of Proposition 3. [One search](../../code/sets/short-digest-merkle-trees/shapes.py) picks the code and the shape of the tree from a grid. [A second](../../code/sets/short-digest-merkle-trees/params.py) spends what is left of the budget on the tree, and picks each level's $\sigma_j$, $c_j\le 2^{15}$ and $b_j$, with $c_h=1$. We take $f=0$ for $h\le 25$, and $f=h-24$ in the deeper trees below.

The budget covers encoding, the tree, sorting, the blocks rebuilt to open, and enough grinding to finish in 99% of runs. As on the Ligero page, a butterfly of the encoding counts as $1/32$ of a call. An inner call counts as one compression, since in the nine rows below its input has at most 477 bits if the salt and level go in the [key](../../conventions.md#hashes), and so does a grinding attempt, by rule (i). Following the times below, we charge 6.5 calls for each digest sorted, and 1.5 for each 64 bytes of a leaf, against 1 in the 256-bit tree.

In the table, each arrow runs from the 256-bit tree to ours. Path sizes are means computed by Lemma 1, with nonces, header and cap, and compare trees of the same shape. Proof sizes are estimates, and give each tree the best code and shape that we found for it.

| Witness bits | Budget | $n_0,h,q$ | $Y_0$ | Bits per sibling | Path bytes | Proof bytes | Saving |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $2^{18}$ | $2^{32}$ | 7, 22, 6 | 0.5 | 210 | 4,135 → 3,386 | 8,306 → 7,603 | 8.5% |
| $2^{18}$ | $2^{38}$ | 5, 29, 4 | 1 | 201 | 3,674 → 2,882 | 7,564 → 6,860 | 9.3% |
| $2^{18}$ | $2^{44}$ | 6, 34, 3 | 1 | 193 | 3,329 → 2,512 | 7,130 → 6,379 | 10.5% |
| $2^{20}$ | $2^{32}$ | 6, 21, 7 | 0.5 | 210 | 4,484 → 3,672 | 12,138 → 11,672 | 3.8% |
| $2^{20}$ | $2^{38}$ | 6, 25, 5 | 0.5 | 201 | 3,936 → 3,088 | 11,357 → 10,575 | 6.9% |
| $2^{20}$ | $2^{44}$ | 6, 29, 4 | 0.5 | 192 | 3,717 → 2,781 | 10,468 → 9,925 | 5.2% |
| $2^{24.6}$ | $2^{32}$ | 5, 21, 9 | 0.25 | 213 | 5,572 → 4,642 | 44,970 → 44,407 | 1.3% |
| $2^{24.6}$ | $2^{38}$ | 4, 25, 6 | 0.25 | 203 | 4,542 → 3,595 | 40,127 → 39,233 | 2.2% |
| $2^{24.6}$ | $2^{44}$ | 7, 30, 4 | 0.25 | 196 | 3,885 → 2,980 | 36,424 → 35,590 | 2.3% |

In every row, the first four terms of Theorem 1(a) are at most $0.871\tau$, $0.085\tau$, $0.002\tau$ and $0.009\tau$, evaluated in floating point, so the bound is below $0.97\tau$. [The script's output](../../code/sets/short-digest-merkle-trees/params.out) lists $w$, $`g_{*}`$, $\theta$, $X$ and the parameters of every level.

The 256-bit tree has a collision term of its own, $1.5\tau^2$ by Theorem 3 of [the Ligero page](../short-proofs/ligero-polynomial-challenges.md), which we do not charge to it. At $2^{20}$ bits and the two smaller budgets, our totals for that tree run 4 and 1% below those of that page, which takes round errors of $2^{-128.5}$ and gives the tree half of the budget.

The saving stays between 466 and 894 bytes as the witness grows, but the rest of the proof grows. With 256-bit digests in place of ours, paths are 46 to 50% of the proof at $2^{18}$ bits, about a third at $2^{20}$, and 11 to 12% at $2^{24.6}$. The saving is least where the 256-bit tree can just afford a code long enough to drop one query, and the dearer sorted tree cannot, as at $2^{20}$ bits with the smallest and largest budgets.

At one witness bit per AND gate, we estimate that a wrap needs at least the largest of these sizes. A BLAKE3 compression has $7\cdot 8\cdot 6\cdot 31=10{,}416$ AND gates, so $2^{18}$ bits hold just 25 compressions. But by Proposition 1 of the Ligero page, the verifier of a hash-based proof computes at least one for every 64 bytes. For a 160 kB proof that is 2,500 compressions, or $2^{24.6}$ bits for hashing alone. Adding a verifier's field arithmetic, that page estimates a full wrap at $2^{25}$ to $2^{26.5}$ bits, for inner proofs of 77.6 and 207 kB. It also [estimates](../../code/short-proofs/ligero-polynomial-challenges/fold.out) multi-round folding with 256-bit trees. Interpolated to $2^{24.6}$ bits, that takes about 41 and 34 kB at the two smaller budgets, against 44.4 and 39.2 kB here, and the 34 kB is also below our 35.6 kB at the largest budget.

### Where the saving comes from

The table below lists path bytes for $2^{18}$ witness bits under several combinations of the three ideas, taken from [the same output](../../code/sets/short-digest-merkle-trees/params.out). Shapes are as above, and the figure in parentheses gives bits per sibling.

| Tree | Budget $2^{32}$ | $2^{38}$ | $2^{44}$ |
| --- | --- | --- | --- |
| 256-bit | 4,135 (256) | 3,674 (256) | 3,329 (256) |
| Short digests | 3,916 (242) | 3,417 (238) | 3,069 (236) |
| Short digests, sorted | 3,726 (231) | 3,217 (224) | 2,883 (222) |
| Short digests, slow nodes | 3,567 (221) | 3,064 (214) | 2,692 (207) |
| All three | 3,386 (210) | 2,882 (201) | 2,512 (193) |
| Slow nodes alone | 3,834 (237) | 3,362 (234) | 2,990 (230) |

"Short digests" are those that tolerate collisions. The last line tolerates none, and [the script](../../code/sets/short-digest-merkle-trees/params.py) sizes each level so that a birthday term of at most $0.083\tau^2$ takes the place of the bound on the mass.

Tolerating collisions saves 219 to 260 bytes, sorting another 186 to 200, and slow nodes another 335 to 371. Sizing the code for $(1+Y_0)n$ points, and changing the shape to suit, takes back 46 to 88.

Sorting and slow nodes can each be left out. A positional tree with slow nodes needs no sorting and no gap codes, and at $2^{18}$ bits it keeps about three quarters of the saving in proof size. A sorted tree with fast nodes keeps about half. With the same shapes, at $2^{20}$ bits the first saves 273 to 582 bytes and the second 54 to 365, which is 59 to 74% and 10 to 47% of the full saving. At $2^{24.6}$ bits they save 334 to 667 and 145 to 413, or 59 to 75% and 26 to 47%.

Some of these trees have inner inputs longer than one block: those with slow nodes alone, just above the leaves, and those with fast nodes at $2^{24.6}$ bits and the two smaller budgets, at the roots. Such calls need the wider hash of rule (i), and the figures count each as one compression.

### Time and memory

[A program](../../code/sets/short-digest-merkle-trees/build_tree.c) builds the three trees of budget $2^{32}$ at full size, on filler columns, with TurboSHAKE256 for the leaves and keyed BLAKE3 for the inner calls. It then opens them in the wire format and checks the openings. [These times](../../code/sets/short-digest-merkle-trees/build_tree.out) are for one core of a Xeon Platinum 8488C, and leave out the encoding and the rest of the proof system.

| Witness bits | Leaves | Sorting | Inner nodes | 256-bit tree, in all | Peak memory | Checking the paths | Mean path bytes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $2^{18}$ | 2.8 s | 3.5 s | 11.4 s | 2.2 s | 2.8 GB | 15 ms | 3,385 |
| $2^{20}$ | 1.9 s | 1.3 s | 10.2 s | 1.4 s | 1.2 GB | 17 ms | 3,668 |
| $2^{24.6}$ | 5.3 s | 1.1 s | 3.1 s | 4.1 s | 1.0 GB | 17 ms | 4,628 |

The means, over 400 openings each, are within 14 bytes of those computed above. An inner call takes 9 to 10 ns, and at that rate the three budgets are about 40 s, 45 minutes and two days of one core. Sorting a digest takes as long as about six calls, and a leaf takes 1.4 to 1.6 times as long as with BLAKE3.

The prover stores the $`2n_{h-f}`$ digests of the upper levels, and needs room to sort: $n$ more digests if $f=0$, and $`2n_{h-f}`$ for one block otherwise. At 32 bytes a digest that is 1 to 19 GB over the nine rows. Where $f>0$, opening rebuilds a share $1-(1-2^{-f})^q$ of the blocks on average, which is at most 12% here.

The verifier makes at most $2^{21.5}$ calls for the tree, or about 30 ms at the rate above, on top of its other work. A junk proof can make it spend that too. Limiting $c_j$ to $2^{13}$ divides the calls by 3.1 to 3.8, and adds 16 to 25 bytes.

Paths vary in length. In [simulation](../../code/sets/short-digest-merkle-trees/params.py), their 99th percentile is 30 to 162 bytes above the mean. A maximum set there leaves a fraction $p\approx 0.99$ of the query tuples usable, and so costs about 1% more grinding in the query round. The lengths of the challenge nonces vary separately.

### No margin

The digests are sized for $2^{128}$ calls, and there is little room beyond that. A birthday attack that spends them all on one deep level of our tree can expect a mass of 80 to 89% of $Y_0$, and the mass grows with the square of the calls. If it exceeds $Y_0$ by just a tenth, [our bound on the first round's error](../../code/sets/short-digest-merkle-trees/params.out) loses 8 to 25 bits for the two smaller witnesses, and 49 to 130 bits for the largest.

## H. Proximity tests against sets

Hash-based proofs usually test their commitments with a scalar challenge. The prover commits to two words $u_0$ and $u_1$, and the verifier draws $z$ and checks that $u_0+zu_1$ agrees with a codeword. Soundness needs that agreement to come from codewords that match $u_0$ and $u_1$ separately. Does it still, if the prover keeps several candidates at each position and chooses among them after it sees $z$?

Suppose that two codewords match the prover's two words at one position fewer than the test demands. A candidate at another position, which is off by 3 in $u_0$ and by 1 in $u_1$, supplies the missing agreement at $z=-3$, where its errors cancel. Each such candidate can buy a challenge, so a prover with $N$ candidates in all can have on the order of $N$ bad challenges. We show that there are still few, compared with a large field, provided that the agreement exceeds $\sqrt{kN}$ by a constant factor, for a code of dimension $k$. This is the usual Johnson bound, with the number of points in place of the length.

The proof follows [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and the bound has the form of the count in their Theorem 5.12. [Our exposition of their bound](../short-proofs/johnson-correlated-agreement.md) goes through the case of one symbol per position. Several symbols per position is the setting of *list recovery*, which [Jeronimo](https://eccc.weizmann.ac.il/report/2026/169/) (2026) treats over prime fields, and which Dao, Kominers and Thaler take up in their Appendix G. [The page on shorter recursive proofs](../short-proofs/proof-codecs-split-merge.md) applies Theorem 4 to its own short digests.

This section has its own symbols. Let $\mathbb{k}$ be an algebraically closed field that contains all the values. Let $S$ be a set of at most $N$ triples $(x,u_0,u_1)\in\mathbb{k}\times\mathbb{k}^r\times\mathbb{k}^r$, in which positions $x$ may repeat. A *codeword* is an $r$-tuple of polynomials of degree below $k$. A subset $A\subseteq S$ is *explained* if there are codewords $P_0,P_1$ with $u_0=P_0(x)$ and $u_1=P_1(x)$ on all of $A$. Given a threshold $a$, a value $z\in\mathbb{k}$ is *bad* if some codeword $P$ has $P(x)=u_0+zu_1$ on an unexplained $A$ with at least $a$ distinct positions.

**Theorem 4 (proximity against sets).** Take integers $a\ge k\ge 2$ and $m\ge 1$, and put

```math
J=\Big\lfloor\frac{ma-1}{k-1}\Big\rfloor,\qquad\Sigma_0=\sum_{j=0}^J\big(ma-(k-1)j\big),\qquad\Sigma_1=\sum_{j=0}^Jj\big(ma-(k-1)j\big).
```

Let $D\ge 0$ be an integer with $(D+1)\big(\Sigma_0-N\binom{m+1}{2}\big)>\Sigma_1$. Then, in any characteristic and for any $r$, the number of bad $z$ is at most

```math
D+2JD+\frac{(4(k-1)JD+J)N}{a-k+1}+JN,
```

and at most $J$ pairs $(P_0,P_1)$ explain a subset with $a$ distinct positions. If $a^2m\ge\gamma(m+1)kN$ for some $\gamma>1$, one may take $D=\lfloor\beta y\rfloor$, where $y=ma/(k-1)>J$ and $\beta=\gamma/(3\gamma-3)$.

For example, with $m=2$ and $a=1.3\sqrt{kN}$, the bound is about $64N\sqrt{N/k}$ when $k$ is large and $N$ is far larger. [We compute](../../code/sets/short-digest-merkle-trees/params.py) $2^{37.0}$ at $(N,k)=(2^{24},2^{10})$, and $2^{49.5}$ at $(2^{32},2^9)$.

The proof passes one polynomial $Q(X,Y,Z)$ through all the triples. This step pays for each triple, and does not care whether two share a position. A codeword $P$ that agrees often enough at $z$ is then a root of $Q(X,Y,z)$. For most $z$, such a root is determined by its value $\pi_0$ at a single point. So agreement with a triple becomes a polynomial equation in $\pi_0$ and $z$, and we can count its solutions.

*Proof.* First let $r=1$. Fix one pair $(P,A)$ for each bad $z$.

*Interpolation.* Build $Q$ from the monomials $X^iY^jZ^l$ with $`i+(k-1)j<ma`$ and $j+l\le D$. There are at least $(D+1)\Sigma_0-\Sigma_1$ of them. For each triple and each $`i'+j'<m`$, require the coefficient of $X^{i'}Y^{j'}$ in $Q(X+x,Y+u_0+Zu_1,Z)$ to vanish. That coefficient is a polynomial in $Z$ of degree at most $D$. So there are at most $N\binom{m+1}{2}(D+1)$ linear conditions, and some $Q\ne 0$ meets them.

For a bad $z$, the polynomial $Q(X,P(X),z)$ has degree below $ma$ and $a$ distinct roots of order $m$, so it is zero. Hence some irreducible factor $\Theta$ of $Q$ has $\Theta(X,P,z)=0$. If $\Theta$ is free of $Y$, then $Z-z$ divides $Q$. That accounts for at most $D$ values, the first term.

*One factor.* Let $\Theta$ have degrees $d\ge 1$ in $Y$ and $c$ in $Z$. Over the distinct factors, $\sum d\le J$ and $\sum dc\le JD$. We want a simple root, but the derivative of $\Theta$ in $Y$ may vanish in positive characteristic. So write $\Theta=R(X,Y^e,Z)$, where $e$ is the largest possible power of the characteristic, or 1 in characteristic 0. Then $R$ is irreducible, has degree $d'=d/e$ in $Y$, and has derivative $R_Y\ne 0$.

The resultant of $R$ and $R_Y$ in $Y$ is nonzero, has degree at most $2d'c$ in $Z$, and is a combination of $R$ and $R_Y$. Fix an $x_0$ at which it is a nonzero polynomial in $Z$, and discard its roots. Over all factors these are at most $2JD$ values, the second term. For each other $z$ of this factor, put $\kappa=e(k-1)$ and expand

```math
\Pi=P^e=\sum_{t=0}^{\kappa}\pi_t(X-x_0)^t.
```

Then $R(x_0,\pi_0,z)=0$ and $\varrho(\pi_0,z)\ne 0$, where $\varrho=R_Y(x_0,Y,Z)$.

*Expansion.* Now $\pi_0$ and $z$ determine the other coefficients, one after another. Write $`R(x_0+\xi,Y+\upsilon,Z)=\sum\varrho_{ij}(Y,Z)\xi^i\upsilon^j`$. Each $`\varrho_{ij}`$ has degrees at most $(d'-j,c)$ in $(Y,Z)$, and $`\varrho_{01}=\varrho`$. For $t\ge 1$ define

```math
\psi_t=-\sum_{2i+j\ge 2}\ \sum_{t_1+\cdots+t_j=t-i}\varrho_{ij}\,\varrho^{2i+j-2}\,\psi_{t_1}\cdots\psi_{t_j},\qquad t_s\ge 1.
```

Every $t_s$ is below $t$, and $\psi_t$ is homogeneous of degree $1+(2i+j-2)+(2(t-i)-j)=2t-1$ in the $`\varrho_{ij}`$. By induction, the coefficient of $\xi^t$ in $R(X,\Pi,z)=0$ gives $\pi_t=\psi_t/\varrho^{2t-1}$ at $(\pi_0,z)$. For a triple $p=(x,u_0,u_1)$, clear the denominators in $\Pi(x)-(u_0+zu_1)^e$ to get

```math
\Gamma_p=\varrho^{2\kappa-1}\big(Y-(u_0+Zu_1)^e\big)+\sum_{t=1}^{\kappa}\psi_t\varrho^{2\kappa-2t}(x-x_0)^t.
```

Its degrees are at most $((2\kappa-1)d',(2\kappa-1)c+e)$. Taking $e$-th powers is injective, so $\Gamma_p(\pi_0,z)=0$ exactly when $P(x)=u_0+zu_1$.

*Counting.* Assign $z$ to an irreducible factor $\Phi$ of $R(x_0,Y,Z)\ne 0$ that vanishes at $(\pi_0,z)$. It has positive degree in $Y$, since $\Phi=Z-z$ would divide $\varrho$. So there are at most $d'$ such $\Phi$, and their degrees $`(d_{\Phi},c_{\Phi})`$ sum to at most $(d',c)$. Let $`S_{\Phi}=\{p:\Phi\mid\Gamma_p\}`$. These triples agree with $P$ for every $z$ assigned to $\Phi$.

Suppose that $`S_{\Phi}`$ has $k$ distinct positions. Interpolate $P_0$ and $P_1$ through $k$ of its triples at distinct positions. Then every $z$ assigned to $\Phi$ has $P=P_0+zP_1$. Its $A$ is unexplained, so it has a triple with $(u_0,u_1)\ne(P_0(x),P_1(x))$ and $u_0-P_0(x)+z(u_1-P_1(x))=0$. This is the cancellation of our example, and the triple determines $z$. That gives at most $N$ values for each $\Phi$, and $JN$ in all, the fourth term.

Otherwise $A$ has at least $a-k+1$ triples $p$ outside $`S_{\Phi}`$. For each of them, $z$ is a root of the resultant of $\Phi$ and $\Gamma_p$ in $Y$, which is nonzero and has degree at most $`d_{\Phi}((2\kappa-1)c+e)+c_{\Phi}(2\kappa-1)d'`$. For one triple, these degrees sum to at most $4(k-1)dc+d$ over $\Phi$, and to at most $4(k-1)JD+J$ over the factors $\Theta$. Counting the pairs $(z,p)$ gives the third term.

*General $r$.* For each unexplained $A$, the vectors $\omega\in\mathbb{k}^r$ for which the projected triples $(x,\langle\omega,u_0\rangle,\langle\omega,u_1\rangle)$ are explained form a proper subspace. Finitely many of these do not cover $\mathbb{k}^r$, so one $\omega$ keeps every bad $z$ bad.

*The list.* There are finitely many explaining pairs, since $a\ge k$ positions determine one. A generic projection of $(u_0,u_1)$ to $\mathbb{k}$ keeps them distinct. Since $\Sigma_0>N\binom{m+1}{2}$, some nonzero $Q(X,Y)$ on the monomials with $`i+(k-1)j<ma`$ vanishes to order $m$ at every projected point. Each projected polynomial is a root of it in $Y$, and its degree in $Y$ is at most $J$.

*The closed form.* We have $\Sigma_0=(k-1)\sum_j(y-j)\ge(k-1)y^2/2\ge\gamma N\binom{m+1}{2}$. Also $y\Sigma_0-3\Sigma_1=(k-1)(J+1)((y-J)^2+J/2)>0$. So $`\Sigma_1/(\Sigma_0-N\binom{m+1}{2})<\beta y<D+1`$. ∎

We can now run the test as two rounds of a set protocol, on a domain of $n\ge k$ positions.

1. The prover sends $S$. The challenge $z$ is uniform in a finite set $\mathcal{Z}\subset\mathbb{k}$.
2. The prover sends a codeword $P$. The challenge is $q$ independent uniform positions.

The prover answers each queried position $x$ with a triple $(x,u_0,u_1)$ of $S$, and the verifier checks that $P(x)=u_0+zu_1$. The verifier never sees the threshold $a$, so the analysis can let it grow with the set.

**Corollary 1 (the two proximity rounds).** Fix $\alpha>0$ and $m$ with $\gamma=\alpha^2m/(m+1)>1$. For $N=\max(|S|,n)$, put $a_N=\alpha\sqrt{kN}$, $a=\lceil a_N\rceil$ and $y_N=m(a_N+1)/(k-1)$. Let $B_N$ be the bound of Theorem 4 with $J,D,a$ replaced by $y_N,\beta y_N,a_N$. Let $A$ be the set of triples in $S$ that pass the check. Let $`\mathrm{Bad}_1`$ say that $z$ is bad, and $`\mathrm{Bad}_2`$ that $A$ has fewer than $a$ positions and yet covers all the queries. Then

```math
\varepsilon_1\le\Big(\frac{N}{n}\Big)^{1.5}\frac{B_n}{|\mathcal{Z}|},\qquad\varepsilon_2\le\Big(\frac{N}{n}\Big)^{q/2}\Big(\frac{a_n}{n}\Big)^q.
```

If neither event occurs and the verifier accepts, then $P=P_0+zP_1$ for one of at most $y_N$ pairs that are fixed by $S$, and that pair explains every answer.

*Proof.* With $N=\zeta n$, we have $`y_N\le\sqrt{\zeta}\,y_n`$ and $a_N-k+1\ge\sqrt{\zeta}(a_n-k+1)>0$. So each term of $B_N$ is at most $\zeta^{1.5}$ times that of $B_n$. Fewer than $a$ positions means fewer than $a_N$, which gives $\varepsilon_2$. If neither event occurs and the verifier accepts, then $A$ has at least $a$ positions and is explained. So $P$ agrees with $P_0+zP_1$ on $a\ge k$ positions, and equals it. ∎

So doubling the set costs these bounds 1.5 bits in the first round, and half a bit per query in the second. That is the polynomial growth that Theorem 1(b) asks for, with any $\theta\ge\max(1.5,q/2)$.

The corollary is a building block for Definition 2. It names no relation or extractor, and it does not cover folding over several rounds. Words that are combined in one test must share a leaf, and every bit of the leaf must enter the combination. With two trees opened at the same $x$, a cheater could mix their candidates, and would have the product of the two sets.

## I. How tight are the bounds?

**Classical attackers.** Lemma 2 is close to tight. In [an experiment at toy size](../../code/sets/short-digest-merkle-trees/mass_game.py), birthday attacks on the leaves of our tree reach a set of about $n(1+Y)$ points, for masses $Y\le 1$. But an enlarged set is not yet a forgery, so Theorem 1 may be loose.

**Quantum attackers.** Theorem 2 stops at about $2^{62}$ queries because of the challenges. What would generic algorithms need to double the set in our tree? That takes about $n_j$ collisions at some level $j$. With Grover's search for the nonce, a valid digest there costs $`W'_j=c_j2^{b_j/2}`$ queries. [We evaluate](../../code/sets/short-digest-merkle-trees/params.py) two published costs at the cheapest level, without their polynomial factors, for the three parameter sets with $2^{18}$ witness bits.

| Quantum memory | Queries | Budget $2^{32}$ | $2^{38}$ | $2^{44}$ | One 256-bit collision |
| --- | --- | --- | --- | --- | --- |
| Large | $`W'_jn_j^{2/3}2^{\sigma_j/3}`$ | $2^{91}$ | $2^{90}$ | $2^{88}$ | $2^{85}$ |
| Small | $`(W'_jn_j)^{4/5}2^{2\sigma_j/5}`$ | $2^{103}$ | $2^{100}$ | $2^{96}$ | $2^{102}$ |

The first line is the search for many collisions of [Bonnetain, Loyer, Schrottenloher and Shen](https://eprint.iacr.org/2025/1690), which meets a lower bound of [Liu and Zhandry](https://eprint.iacr.org/2018/1096) for a random function. The second is the algorithm of [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847), with their adjustments for a costly function and for many collisions taken together. By these estimates, doubling our set costs about as much as one collision in a 256-bit tree, give or take about six bits.

**Other constructions.** The limits of Sections E and F hold only in their models, and general lower bounds are far weaker. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) show that a succinct argument for NP in the random-oracle model asymptotically needs on the order of $\log_2^2t/\log_2B$ bits, to withstand $t$ calls when its honest prover makes $B$. They assume the randomized exponential-time hypothesis, a salted form of soundness, and a deterministic verifier whose calls are non-adaptive, which ours are not. They also bound a subvector commitment and its opening together, and build on [Chiesa and Yogev](https://eprint.iacr.org/2020/1427), who give barriers, under complexity assumptions, to arguments whose verifiers make few queries to the oracle. At our budgets the expression for arguments is at most 64 bytes, before its constant, so there may be a good deal of room left. Two other pages give lower bounds for [hash-based openings](../signing/opening-signature-floors.md), and for [timed openings with slow verifiers](../short-proofs/slow-verifier-opening-floors.md).
