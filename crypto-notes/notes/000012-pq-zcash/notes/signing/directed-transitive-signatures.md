# Stateless and private directed transitive signatures from LWE

A signer vouches for the edges of a directed graph, one at a time: $s$ delegates to $m$, say, and later $m$ delegates to $t$. With *directed transitive signatures*, anyone who holds the signatures on $(s,m)$ and $(m,t)$ can compose them into a signature on $(s,t)$, of the same length, without asking the signer. Yet nobody should be able to forge a signature on a pair that no path joins. [Micali and Rivest](https://doi.org/10.1007/3-540-45760-7_16) (CT-RSA 2002) built transitive signatures for undirected graphs, and asked whether directed ones exist.

These notes develop lattice tools for [letting anyone merge two proofs into one](../../07-recursion.md), and this page tries them on that question. It is an excursion from our study of [signing](../../04-signing.md), and no ledger design uses it.

From LWE, without circular security, we construct a scheme whose signer keeps no state. Any two valid signatures with matching ends compose, any number of times. Forging is hard on every graph, even one with cycles that the adversary chooses adaptively. A second scheme, which needs LWE at two further choices of parameters, does all this and also hides the path: given honestly generated keys and fresh randomness, a composed signature is statistically close to one from the signer. Some definitions in the literature ask for more than ours (Section 9), and we do not settle the question under those.

These are asymptotic feasibility results: at security parameter $\lambda=128$, the polynomials are so large that neither scheme gives any security. We write the proofs for classical adversaries. Section 9 carries them over to quantum adversaries with classical signing queries, provided that LWE and the tools hold against those.

## 1. The ideas

The obvious signature on $(s,t)$ lists the signed edges of a path. It grows with the path, and reveals it. *Proof-carrying data* (PCD) looks like the cure: each signature carries a fixed-length proof that it either is a signed edge or was made from two signatures with valid proofs. If we could extract the whole history from such a proof, a forgery would lead back to a forged edge.

The PCD that we have from LWE promises less. Before setup, the reduction fixes a circuit, the *decider*, that sorts claims into good and bad. From a proof of a bad claim it can then extract one step that leads from good claims to a bad one. The decider that we want asks whether a path leads from $s$ to $t$, and it cannot be fixed in advance, because the adversary picks the graph after seeing the key. We get around this in three moves.

**Keep the history shallow.** A reduction can instead guess its way down the tree of compositions, left or right at each merge, until it reaches a forged edge. Every guess halves its success probability, so the tree must have logarithmic depth. In an acyclic graph with $N$ signed edges a walk has at most $N$ edges, and it is enough that composition rebalances the tree.

Cycles spoil this, since composing a signature on $(s,s)$ with itself doubles the walk each time. But a signer who remembers the graph can route every cycle through special points, *hubs*, at which composition recognizes a loop and drops it. Walks then have $O(N^2)$ edges, and the reduction loses a factor of $O(N^4)$. This is Theorem 2.

**Move the state into the reduction.** A stateless signer cannot remember the graph, but the reduction, which answers every signing query, can. So the real signer signs a meaningless pseudorandom string for each edge. Composition treats two such strings as ciphertexts, runs the stateful scheme's composition on them homomorphically, and proves with PCD that it did so.

Only in the security proof do the strings become encryptions of stateful signatures, and the adversary cannot tell. Now there is a decider that can be fixed in advance: it asks whether the string decrypts to a valid stateful signature. Masking the strings and using proofs that hide their history also makes the scheme private. This is Theorem 3. It needs circular security, because it computes indefinitely under one key, using an encryption of that key's own secret.

**Order the keys.** To remove that key cycle, we allow plaintexts to move only from earlier keys to later ones. A binary counter can stretch $\lambda$ keys over $2^{\lambda}-1$ steps, provided that a walk grows at one end only. Hubs cut a walk into stretches that grow in just this way, apart from a middle stretch that needs more care. This gives our main result, Theorem 1.

Without privacy there is a much simpler way to remove the state, from fewer assumptions (Theorem 4). Each signature carries a tag, with keys that in the security proof can read everything under lower tags. Composition folds the side with the lower tag under the keys of the higher. If the tags are equal, the walk has made a loop, which is dropped.

Finally, Sections 7 and 8 ask what can be done with no signer to help. Suppose that a circuit lists a set of at most $w$ vertices after the adversary has run, and that the adversary has proved a path from $s$ to a vertex outside that set. Hidden sets of landmark vertices, of rising density, then let a reduction find an edge that leads from $s$ or the set to a vertex outside the set, at a loss of $(\lambda w)^{2+o(1)}$ for polynomial $w$ (Theorem 11). Corollary 12 realizes this with a trusted setup, and with either a depth fixed at setup or circular security.

## 2. Definitions, tools and results

Vertices are named by $n$-bit strings, for a polynomial $n$, and the security parameter $\lambda\ge 32$ is a power of 2. Adversaries are polynomial-size circuits that make at most $N\ge 1$ signing queries, where $`16N^2<2^{\lambda}`$. The *log* is the list of these queries and their answers.

### Signatures

We follow [Camacho](https://eprint.iacr.org/2011/439)'s Definitions 1 and 2, but allow composition to be randomized, and add privacy. $\mathsf{Gen}$ outputs a key pair $(\mathsf{tsk},\mathsf{tpk})$. The algorithms $\mathsf{Sign}(\mathsf{tsk},s,t)$ and $\mathsf{Comp}(\mathsf{tpk},s,m,t,\sigma,\sigma')$ and the deterministic $\mathsf{Vf}(\mathsf{tpk},s,t,\sigma)$ run in one fixed polynomial time, and all signatures have one length. A *stateful* scheme departs from those definitions in that $\mathsf{Sign}$, and only $\mathsf{Sign}$, may store its queries and take time $\operatorname{poly}(\lambda,N)$.

- A scheme is *correct* if, for all keys and all randomness, outputs of $\mathsf{Sign}$ verify, and $\mathsf{Comp}$ maps any valid $\sigma$ for $(s,m)$ and any valid $\sigma'$ for $(m,t)$ to a valid signature for $(s,t)$. The inputs need not be honestly made.
- It is *unforgeable* if an adversary, given $\mathsf{tpk}$ and $\mathsf{Sign}$ as an oracle, has only a negligible probability $\mathsf{Adv}$ of finding a valid signature for a pair $(s,t)$ such that no nonempty path of queried edges leads from $s$ to $t$.
- It is *private* if, for all but a negligible share of keys, the outputs of $\mathsf{Sign}$, and of $\mathsf{Comp}$ on any valid inputs, are statistically close to one distribution that depends only on $\mathsf{tpk}$, $s$ and $t$.

Privacy meets, for directed edges, Micali and Rivest's requirement that composed signatures be indistinguishable from signed ones, and it is in the spirit of the strong context hiding of [Ahn et al.](https://eprint.iacr.org/2011/096) (Definition 2.4). Since it allows any valid inputs, it gives the *complete* context hiding of Attrapadung, Libert and Peters (ASIACRYPT 2012), as [Deiseroth et al.](https://eprint.iacr.org/2013/217) state it (Definition 2.3). Section 9 compares our notion with stronger ones.

### Proof-carrying data

We use Definitions 1 to 5 of [proof-carrying data with fault extraction](../recursion/fault-extracting-pcd.md). A step is a tuple of an output message, some input messages and some local data. A predicate decides which tuples are *compliant*, using public data that we call its *index* $\mathsf{ix}$. A compliant tuple with no input is a *source*, and one with two inputs is a *merge*. Given public parameters $\mathsf{pp}$, the prover $\mathsf{P}$ maps a compliant tuple, and any proofs of its inputs that the verifier $\mathsf{V}$ accepts, to an accepting proof of its output. This is *completeness*.

A *decider* $G$ is a circuit that calls messages good or bad, and a *fault* is a compliant tuple with good inputs and a bad output. *Fault extraction for size* $\bar{s}$ asks for a second setup $`\mathsf{Gen}^*(G)`$, for $\lvert G\rvert\le\bar{s}$, that outputs a trapdoor along with parameters indistinguishable from honest ones. Even given the trapdoor, an adversary must be unable to prove a bad message without the extractor finding a fault. We write $\varepsilon_P$ for the sum of these two errors.

We use four LWE assumptions, each with polynomial hardness only and none with circular security. *LWE*, unqualified, means the first two: *base LWE* (Assumption 41 of that page, with a modulus $q=O(\lambda^3\log^3\lambda)$), and the LWE from which [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) build batch arguments (their Theorem 7). Our private schemes also need the other two: the LWE behind the correlation-intractable hash of [Peikert and Shiehian](https://eprint.iacr.org/2019/158) (their Corollary 5.2), and base LWE at a larger modulus $\mathsf{q}=\tilde{O}(\lambda^4)$. *Circular LWE* is a separate assumption, Assumption 42 of the same page.

That page gives two systems with fault extraction and fixed proof length, once its Theorems 12 and 49 supply the tools. Its Theorem 18 allows any depth, under LWE and circular LWE. Its Theorem 34 fixes the depth at setup, under LWE alone. Two more come from its companion, [the LWE construction](../recursion/lwe-proof-carrying-data.md).

**PCD-1** (Theorem A1 there). Under LWE, every predicate has, for every polynomial $\bar{s}$, a system with a deterministic prover and fault extraction, with no bound on depth or on the reuse of proofs. Its proof length is fixed. For a fixed number of inputs, that length is linear in the length of a tuple, and polylogarithmic in $\bar{s}$ and in the size of the predicate. The parameters and running times grow with $\bar{s}$. After $2^{\lambda}-1$ steps, or given a preimage of a public string, a prover can make proofs for which only completeness is proved.

**PCD-2** (Theorem A2 there). Under all four assumptions, the prover can also be randomized so as to hide the history. It is complete for all randomness. Its output is statistically close to one distribution that depends only on $\mathsf{pp}$, $\mathsf{ix}$ and the output message: the largest distance, over all compliant tuples and accepting input proofs, has a negligible mean over $\mathsf{pp}$. Extraction may fail from a depth of about $2^{\lambda}$. Honest parameters have a *simulation trapdoor*, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates it, since it is a preimage of a uniform public string, but whoever found it could forge proofs.

Both theorems are asymptotic, and they dispose of small $\lambda$ by a convention. For the finitely many $\lambda$ at which $\bar{s}$ plus the size of the predicate exceeds $2^{\lambda}$, the verifier accepts exactly the empty proof.

We always use fault extraction through the next lemma, which adds an oracle to Lemma 6 of [the fault-extraction page](../recursion/fault-extracting-pcd.md).

**Lemma 5 (soundness for a decider).** Draw $\mathsf{ix}$, a decider $G$ of size at most $\bar{s}$ and a string $\mathsf{ad}$ before $\mathsf{pp}$. Give the adversary $\mathsf{ix}$, $\mathsf{pp}$ and an efficient stateful oracle that runs from $\mathsf{ad}$ and $\mathsf{pp}$. It proves a bad message with probability at most $\varepsilon_P$ plus the probability that, under $`\mathsf{Gen}^*(G)`$, the extractor outputs a fault.

*Proof.* For a fixed triple $(\mathsf{ix},G,\mathsf{ad})$, the adversary with its oracle and the test of its output are circuits with advice. Apply both properties of fault extraction, and average over the triple. ∎

### Encryption

We use Regev encryption with bootstrapped gates, from Section 8 of [the fault-extraction page](../recursion/fault-extracting-pcd.md). Its useful feature is that there are no invalid ciphertexts. Every $\kappa$-bit string is a vector modulo $q$. Its *phase* is its inner product with the secret key, and it decrypts to 0 or 1 according to whether the phase is nearer to 0 or to $q/2$.

$\mathsf{Enc}(\mathsf{pk},b)$ adds $\mathsf{pk}\cdot\rho$, for a random $`\rho\in\{0,1\}^J`$, to a noiseless encoding of $b$. Under a *real* key, an LWE matrix with noise at most $B$, this adds noise at most $JB$. Under a *uniform* key the result is within $2^{-\kappa}$ of uniform, on average over the key, by the leftover hash lemma (Lemma 47 there). The parameters of Definition 40 there satisfy $`JB\le B_{\text{out}}/2<q/8`$. We evaluate circuits in two ways.

**(Ch) A chain of keys** (Theorem 49 and Lemmas 47 and 50 there). As in the LWE construction's tool (K), $\mathsf{Key}(\zeta)$ draws a chain of depth $\delta$, in which each secret is encrypted under the next key, ending in $\mathsf{sk}$ and $\mathsf{pk}$. The string $\mathsf{ek}$ holds the evaluation keys and an encryption of $\zeta$ under the first key. $\mathsf{Ev}(\mathsf{ek},F)$ evaluates $F$ and refreshes its outputs to the last level. It is deterministic and defined for all strings $\mathsf{ek}$. For every output of $\mathsf{Key}$ and every circuit $F$ of depth at most $\delta$, its result decrypts under $\mathsf{sk}$ to $F(\zeta)$. Even for a $\zeta$ that the adversary chooses beforehand, the pair $(\mathsf{ek},\mathsf{pk})$ is indistinguishable from uniform, with an error $\varepsilon_K$ of $\delta+1$ times that of base LWE, plus $\lvert\zeta\rvert 2^{-\kappa}$.

**(Ci) One circular key** (Construction 44 of the fault-extraction page). Gates are evaluated correctly on all strings, to any depth. $\mathsf{Boot}$ re-encrypts the bit in any string, with noise at most $`B_{\text{out}}/2`$ (Lemma 45). Under circular LWE, $\mathsf{pk}$ is indistinguishable from uniform given the evaluation key $\mathsf{ek}$, with error $\varepsilon_C$ (Lemma 50(d)).

One-way functions give the rest. We take a pseudorandom generator $`f:\{0,1\}^{\lambda}\to\{0,1\}^{2\lambda}`$, whose error $\varepsilon_f$ also covers its longer stretch in Section 6, and a PRF with error $\varepsilon_R$. We also take ordinary signatures that are stateless, deterministic and perfectly correct, with verification key $\mathsf{vk}$ and EUF-CMA error $`\varepsilon_{\sigma}`$. Their keys serve a single $\mathsf{tpk}$. Each $\varepsilon$ is the largest over its uses.

### Results

**Theorem 1 (stateless and private).** Under the assumptions of PCD-2, there is a correct, private, stateless scheme whose keys are ordered so that none reads its own or a later secret. Its $\mathsf{Adv}$ is at most the bound of Theorem 2 plus

```math
\varepsilon_R+\varepsilon_K+N\ell 2^{-\kappa}+18\lambda^3\varepsilon_F+2\varepsilon_f+\varepsilon_P+\varepsilon_{\sigma}+2^{1-\lambda},
```

where $\ell$ is the signature length in Theorem 2, and $\varepsilon_F$ is the advantage in telling one key of Section 5 from uniform.

**Theorem 2 (stateful).** Under LWE there is a correct stateful scheme with

```math
\mathsf{Adv}\le 2^{10}N^4\big(\varepsilon_{\sigma}+(2\lambda+1)\varepsilon_B\big),
```

where $\varepsilon_B$ is $\varepsilon_P$ plus twice the IND-CPA advantage for one encrypted query of Section 3.

**Theorem 3 (removing state with a circular key).** Under circular LWE and the assumptions of PCD-2, every correct stateful scheme $\Sigma$ with signatures of length $\ell$ yields a correct, private, stateless scheme with

```math
\mathsf{Adv}\le\mathsf{Adv}_{\Sigma}+\varepsilon_R+\varepsilon_C+\varepsilon_P+\varepsilon_{\sigma}+N\ell 2^{-\kappa}.
```

**Theorem 4 (removing state, without privacy).** Under LWE, every such $\Sigma$ yields a correct stateless scheme with $`\mathsf{Adv}\le\mathsf{Adv}_{\Sigma}+\varepsilon_R+\varepsilon_0+\varepsilon_1`$, where $\varepsilon_1$ and $\varepsilon_0$ are given by (1) and (2) in Section 6.

In these bounds each $\varepsilon$, and also $`\mathsf{Adv}_{\Sigma}`$, is taken for circuits larger than the adversary by $\operatorname{poly}(\lambda,N)$, since a reduction runs the setup, runs the signer on every query, and decides its event from the log and the output. In Theorem 2, $`\varepsilon_{\sigma}`$ allows $2N$ signed messages.

Correctness obliges $\mathsf{Comp}$ to return a valid signature even when a tree or a counter has no room left. The schemes of Theorems 2 and 4 then return a *pass*, a string that verifies for every pair, and the proofs show that a pass is hard to find. In Theorems 1 and 3, the simulation trapdoor of PCD-2 would likewise let its finder sign any pair.

The bounds are vacuous for adversaries that run for time $2^{\lambda}$, and the *loss* $2^{10}N^4$, the factor that multiplies the errors, reaches $2^{\lambda}$ at $N=2^{(\lambda-10)/4}$. It reaches the cost of attacking base LWE, which is far lower, well before that. At $\lambda=128$, the predicate of Theorem 1 has more than $2^{128}$ wires, and so have those of Theorems 3 and 4 applied to the scheme of Theorem 2 (Section 9). So the convention for small $\lambda$ applies, and anyone can sign any pair. Theorem 2 has no concrete security level either, since the bounds of its PCD system are asymptotic.

## 3. A stateful signer: proof of Theorem 2

### Hubs

Suppose that the signer is asked for $(a,b)$ and then for $(b,a)$. It signs the first edge as it is. The second closes a cycle, so the signer invents a hub $u$, and signs $b\to u$ and $u\to a$ instead. Composing the two signatures gives the walk $a\to b\to u\to a$, and composing that with itself would give

```math
a\to b\to u\to a\to b\to u\to a.
```

A signature of fixed length cannot list its whole walk, but it can show its first and last hub. That is enough to notice that the left walk's last hub is the right walk's first, and to drop the loop between them. We are back at $a\to b\to u\to a$.

As the graph grows, its strongly connected components merge, and a cycle may pass through several old hubs. So we rank hubs by the size of their components, in such a way that every cycle has just one hub of highest rank.

The signer keeps a representative $\mathsf{r}$ for each strongly connected component. When components merge, the representative of the largest survives. Asked for $(x,y)$, the signer adds the edge to its graph. If $x$ and $y$ now lie in one component $C$, as they do when $x=y$, it signs two *halves* under $\mathsf{vk}$: one from $x$ to the hub $(\mathsf{r},k)$, and one from that hub to $y$. Here $k=\min(\lambda,1+\lfloor\log_2\lvert C\rvert\rfloor)$ is the hub's *rank*. Otherwise it signs the plain edge.

Halves and plain edges are *pieces*. Hubs are encoded differently from vertices, which have rank 0, and no encoding has rank above $\lambda$. A walk of signed pieces between vertices gives a nonempty path of queried edges, since the halves at a hub touch only members of one component, which contains a cycle. A walk is *reduced* if it never returns to a hub having met only lower ranks on the way.

**Lemma 6 (reduced walks are short).** A closed walk of signed pieces visits a hub. If it visits two different hubs of rank $k$, it visits a higher rank. A reduced walk of signed pieces has at most $16N^2$ pieces.

*Proof.* Take the piece of the closed walk that was the last to be issued for the first time. At that moment all vertices on the walk, and the representatives in all its hubs, reach each other. So this piece is a half, and its component holds them all. Components only merge, and a change of representative at least doubles the size, so two different hubs of rank $k$ were issued for disjoint components. These have at least $2^k$ vertices together, and the hub of the last piece has rank above $k$.

Now fix a vertex $v$ on a reduced walk. Between the first and last visits to $v$ the walk is closed, so its highest rank belongs to one hub, which is visited once because the walk is reduced. Split the walk there and repeat on each side, where the highest rank is lower. There are at most $2N$ vertices, hence at most $\log_2(2N)+1$ ranks of hubs, and so at most $4N$ visits to $v$. Every piece has a vertex at one end, and each visit touches at most two pieces, which gives $2N\cdot 4N\cdot 2=16N^2$. ∎

### Proving that a walk is reduced

To decide whether two reduced walks join into a reduced walk, we need only a short summary of each. The *profile* of a walk gives, for each $k\ge 1$, the first hub $\varphi_k$ and the last hub $\omega_k$ of rank at least $k$, if there are any, counting the walk's ends. Reduced walks $L$ and $R$ that meet at $m$ join into a reduced walk exactly if they pass the *merge test*: $\omega_k^L\ne\varphi_k^R$ for every $k$ above the rank of $m$ at which both exist.

An adversary's table of entries $\varphi_k,\omega_k$ need not come from a walk. We call it *well formed* if it is the profile of its own *outline*, the sequence that runs from the start through $\varphi_1,\varphi_2,\ldots$ and then $\ldots,\omega_2,\omega_1$ to the end. Merging well-formed profiles gives a well-formed profile.

A PCD message has two ends, a profile and a *height* $h\le 2\lambda$, and inputs lie one height below their output. Sources are pieces with their profiles and signatures under $\mathsf{vk}$, at height 0 only. A unary step, allowed into odd heights only, copies the ends and the profile. A merge checks that its inputs meet and pass the merge test, and sets the ends and profile of the joined walk.

Messages also carry the means for the reduction to look down their history. The public key has two *slots*. Each is a chain of keys (Definition 27 of [the fault-extraction page](../recursion/fault-extracting-pcd.md)), with a block of the chain for each height, and holds an encrypted *query*. Under $\mathsf{Gen}$ both queries are zero, or *null*. The reduction can instead *plant* query $l$, which holds a height $l$ and a direction bit $\pi_h$ for each $h>l$, and nothing else.

Every message has one ciphertext for each slot, evaluated under its height's block. At heights $h\ge l$ it decrypts to the message's *trail*, the list of tuples from its own down to height $l$, without their ciphertexts. To compute a trail at height $h>l$, a step puts its own tuple in front of the trail of input $\pi_h$, or of its only input. We prove all these steps with Theorem 34 of that page, at depth $D=2\lambda$. It allows a separate index for each height, in which we name the height and its blocks.

### Signatures and composition

Composition has to rebalance trees, and it cannot look inside a proof. Fortunately, joining two 2-3 trees changes only nodes on their *spines*, the leftmost and rightmost paths. So a signature leaves the spines open, and proves only what hangs off them.

A *part* is a 2-3 tree of level below $\lambda$ whose leaves, at level 0, are pieces. It is shown as its end leaves (a single leaf once) and the subtrees that hang off its two spines. A shown subtree of level $i$ is a proved message of height $2i$. To *join* two parts, hang the lower root on the facing spine of the other tree, one level up, or make a new root if the levels are equal. Split any node with four children, working upward. Then prove the nodes that have left the spines, from the bottom up. Each takes two heights, which is enough for two or three children.

A signature is a sequence of parts that leads from the vertex $s$ to the vertex $t$, cut at the hubs of its profile. That is, each part has the profile of its two ends alone, and the cuts are hubs whose ranks rise strictly and then fall strictly, except that the top two may tie. $\mathsf{Vf}$ checks this, along with the proofs, the shapes of the trees and the ends. It also checks that all shown profiles are well formed, and that the shown messages pass the merge test when merged from left to right. A proved message of height $2\lambda$ is a pass, and $\mathsf{Vf}$ accepts it for every pair.

If an input is a pass, $\mathsf{Comp}$ copies it. Otherwise it takes the highest $k$, if any, with $\omega_k^L=\varphi_k^R$, and drops everything between the last cut of $L$ and the first cut of $R$ at that hub. It then finds, by position, which of the remaining cuts are first or last visits in the new profile, and joins the parts between them. If a root reaches level $\lambda$, it proves that root whole, and outputs it as a pass.

**Correctness.** If no $k$ has $\omega_k^L=\varphi_k^R$, the inputs pass the merge test. Otherwise the new meeting point has rank $k$, so the test concerns only higher ranks, where the entries differ. Next, every bracketing of the shown messages tests the same pairs of points in their outlines, namely those with a meeting point strictly between them and only lower ranks on the way. So the merges that $\mathsf{Comp}$ must prove are all compliant, and completeness gives their proofs.

### Unforgeability

Call a message of height $h$ *true* if some reduced walk of signed pieces has its ends, its profile and at least $2^{\lfloor h/2\rfloor}$ pieces, and *false* otherwise. Merges and unary steps preserve truth, and a false source is a forgery under $\mathsf{vk}$. By Lemma 6, every message of height at least $h_0=2\lfloor\log_2(16N^2)\rfloor+2$ is false. Since $h_0\le 2\lambda$, a forgery, whether or not it is a pass, shows a false message with an accepting proof.

Truth depends on the log, so it cannot be the decider. But the reduction can compute it once the run is over. By Lemma 6, the walks through lower ranks link the hubs of rank $k$ into an acyclic graph. So the longest reduced walks with inner ranks at most $k$ can be found rank by rank, as longest paths, and a profile cuts a walk into $O(\lambda)$ of these.

**Claim (U).** An adversary with $\mathsf{tpk}$ and the signing oracle proves a false message with probability at most the bound of Theorem 2.

*Proof.* We extend a trail of false messages downward, one height at a time, alternating between the slots. Let the bits $\pi_h$ be uniform, and plant query $l$ alone. Let $p_l$ be the probability that the adversary proves a false message and, if its height is at least $l$, its trail ends in a compliant tuple of height $l$ with a false output. We start at $l=2\lambda+1$, with both slots null, where this is the probability to be bounded.

For $l\ge 1$, that last tuple has a false input. Query $l$ does not contain $\pi_l$, so $\pi_l$ points to a false input with probability at least $1/2$. Plant query $l-1$ in the other slot. The event reads only the first slot's secret, so this costs one IND-CPA advantage.

Now let a decider hold the secrets of both slots. It checks that each trail that the message is high enough to have consists of compliant tuples, and leads from the message along $\pi$ down to height $l$ or $l-1$, and that the two trails agree down to height $l$. This decider is fixed in advance and has no fault. So by Lemma 5, except with probability $\varepsilon_P$, the second trail continues into the false input. Finally make the first slot null, which costs another IND-CPA advantage, as the event now reads only the second secret. Hence $`p_{l-1}\ge p_l/2-\varepsilon_B`$.

For $l>h_0$ every input is false, so no factor of 2 is lost. The total loss is therefore $2^{h_0}\le 2^{10}N^4$. At $l=0$ the trail ends in a forged piece, so $`p_0\le\varepsilon_{\sigma}`$. This proves the claim, and Theorem 2. ∎

### Acyclic graphs

Suppose that the graph is promised to be acyclic, the case that [Altuğ and Chen](https://eprint.iacr.org/2018/926) treat. Then there are no hubs, and a walk has at most $N$ pieces. So our signer needs no state, and the loss falls to $4N^2$.

The promise matters. If that signer ever signs a cycle, anyone can compose the cycle's signature with itself, and reach a pass within $\lambda$ joins. The same attack works on our stateful signer if it is cloned, since one copy will sign $(a,b)$ and the other $(b,a)$, both as plain edges.

## 4. Removing the state: proof of Theorem 3

The stateless signer never runs $`\mathsf{Sign}_{\Sigma}`$. It only leaves room for the reduction to do so, by signing strings that could be ciphertexts.

**The scheme.** Fix the randomness of $`\mathsf{Comp}_{\Sigma}`$, so that it is a circuit defined on all inputs. $\mathsf{Gen}$ draws $`\mathsf{tpk}_{\Sigma}`$ and discards its secret. It also draws an evaluation key $\mathsf{ek}$ of (Ci), a *uniform* $\mathsf{pk}$, and $\mathsf{vk}$. These four form the index, and $\mathsf{pp}$ comes from PCD-2.

A message is $(s,t,\hat{\sigma})$, where $\hat{\sigma}$ consists of $\ell$ strings of $\kappa$ bits, one for each bit of a signature of $\Sigma$. There are three kinds of step.

- A source starts from strings $`\hat{\sigma}_0`$ that come with a signature under $\mathsf{vk}$ on $`(s,t,\hat{\sigma}_0)`$.
- A merge of messages for $(s,m)$ and $(m,t)$ evaluates $`\mathsf{Comp}_{\Sigma}`$ on their strings, gate by gate.
- A unary step keeps the ends and the strings, and serves to rerandomize a signature.

Every step then *masks* each string $x$, replacing it by $\mathsf{Boot}(\mathsf{ek},x)+\mathsf{pk}\cdot\rho$, with its own $`\rho\in\{0,1\}^J`$ from the local data.

$\mathsf{Sign}$ takes $`\hat{\sigma}_0=\mathsf{PRF}(s,t)`$, signs it and runs $\mathsf{P}$ on the source. $\mathsf{Comp}$ runs $\mathsf{P}$ on a merge. A signature is $\hat{\sigma}$ with its proof, so correctness is the completeness of PCD-2.

**Unforgeability.** Whether the adversary has won can be read off its output and the log, so we may change the game in indistinguishable steps. First make each $`\hat{\sigma}_0`$ uniform, stored for repeated queries, at a cost of $\varepsilon_R$. Next make it $`\mathsf{Enc}(\mathsf{pk},\mathsf{Sign}_{\Sigma}(s,t))`$, which under a uniform key costs $N\ell 2^{-\kappa}$. Then make $\mathsf{pk}$ real, at a cost of $\varepsilon_C$. The stateful signatures are now planted.

Let $G$ test that $\hat{\sigma}$ decrypts to a valid signature of $\Sigma$ for $(s,t)$. A mask never changes a plaintext, since its noise is at most $`B_{\text{out}}/2+JB<q/4`$ for all $x$ and $\rho$. A merge preserves validity, since $\Sigma$ is correct on *all* valid pairs. So the only faults are sources whose text was never signed. A forger against $\mathsf{vk}$ can run $`\mathsf{Gen}^*(G)`$ and the extractor itself, so a fault is extracted with probability at most $`\varepsilon_{\sigma}`$. By Lemma 5, except with probability $`\varepsilon_P+\varepsilon_{\sigma}`$, a forgery decrypts to a forgery for $\Sigma$.

**Privacy.** In the real scheme $\mathsf{pk}$ is uniform, so the mask erases whatever it is added to: on average over $\mathsf{pk}$, the output $\hat{\sigma}$ is within $\ell 2^{-\kappa}$ of uniform. Given $\hat{\sigma}$, PCD-2 fixes the distribution of the proof. Markov's inequality turns these averages into a bound for all but a negligible share of keys. ∎

The randomness must be fresh and secret at each call. Repeating it forfeits privacy, but not unforgeability.

If privacy is not needed, we can drop the masks and use Theorem 18 of [the fault-extraction page](../recursion/fault-extracting-pcd.md) in place of PCD-2. With Theorem 2, this gives a stateless scheme under LWE and circular LWE. We know of no pass for that scheme, though we have no proof that none exists.

## 5. Removing the key cycle: proof of Theorem 1

Now the keys are ordered, and a ciphertext under one key may be computed only from plaintexts under earlier keys. We need polynomially many keys to last for exponentially many compositions.

For a walk that grows at one end, a binary counter does this. Keep one stretch of the walk for each set bit in the number of steps so far, under that bit's key. The step from 3 to 4 opens the stretches under keys 0 and 1, joins them to the new material, and stores the result under key 2. The step from 4 to 5 stores the new material under key 0, and carries the ciphertext under key 2 along unopened. We call such a structure a *tape*. Its new material must come from keys earlier than all of its own.

Ranks supply that order. A signature of Theorem 2 climbs through hubs $\varphi_1,\varphi_2,\ldots$ and descends through $\ldots,\omega_2,\omega_1$. In a composition, the climb from $\varphi_k$ to $`\varphi_{k+1}`$ is either the left input's, unchanged, or the right input's, extended at its start by material that we can keep under earlier keys. So each climb fits on a tape, and so does each descent. Only the middle, at the top rank, can grow from both inputs at once. It gets a *stack* of tapes, in which the lower input is absorbed into the higher and a tie moves one tier up. A middle at tier $g$ must show a *weight* of at least $2^g$, where weight is a measure of length that can be read off its trees. At a tie the weights add, and no middle can weigh as much as $2^{2\lambda-1}$, so $2\lambda$ tiers suffice.

Two difficulties remain. Privacy requires us to hide the counters. And good inputs must always give a good output, even at counter values that no efficient adversary could reach, so something must deal with overflow. For this the reduction sets a tripwire. The index holds a uniform string $`\eta\in\{0,1\}^{2\lambda}`$, which the reduction replaces by $f(\gamma_0)$ for a random $\gamma_0\ge 1$. A counter cannot overflow without reaching $\gamma_0$, and at that moment its tape records a preimage of $\eta$, which it never loses. The decider asks nothing more of such a tape or of later ones, but an adversary that produces one lets us invert $f$.

### Cells

We use the packed ciphertexts, or *cells*, from Section 3 of [the LWE construction](../recursion/lwe-proof-carrying-data.md), and the *wheel* keys from its Section 7. A real key of either kind contains an encryption of all earlier secrets. So under any key we can evaluate a circuit $F$, of preset depth, that reads the earlier secrets and has existing strings as constants. Below, $\xi$ is randomness.

- $\mathsf{Pack}(F;\xi)$ is defined for all keys. It turns $l$ bits into a cell of $(1+1/(2\lambda))l+\operatorname{poly}(\lambda)$ bits, so cells can be nested $2\lambda$ deep at polynomial length. Under a real key it decrypts to the value of $F$ for every $\xi$, and every string decrypts to something.
- Under a real wheel key, $\mathsf{Copy}(F;\xi)$ is a vector modulo $\mathsf{q}$ whose phase is within $\mathsf{q}/8$ of the phase of the vector that $F$ outputs. So we can shift a phase without reading it.
- Under uniform keys both are within $2^{-\kappa}$ of a fixed distribution, for all $F$, on average over the keys. Given the earlier secrets, a real key is indistinguishable from uniform, with error $\varepsilon_F$.

In the letters of that page's tool (E), we take $L=2\lambda$, and let $\delta$ be the length of a pair of the elements defined next. With $\kappa_b$ the fixed overhead of a cell, a tape then has fewer than $9\lambda\kappa_b$ bits, within a cell's capacity of $5L\kappa_b$. The preset depths allow $O(\lambda^2)$ products of elements.

### Elements

An encrypted computation cannot stop to complain, so we turn joining into a product that is defined on everything.

A *token* is a preimage of $\eta$ under $f$, or a pass of Section 3. A *row* is a single part that passes $\mathsf{Vf}$'s tests of proofs, shape, chained ends, well-formed profiles and merges. We omit the tests on cuts, and test the ranks of whole lists instead. A row's *weight* is the sum of $3^{\text{level}}$ over its shown subtrees, at most $3^{\lambda-1}$. So $2\lambda+1$ rows weigh less than $2^{2\lambda-1}$.

An *element* is a row, the unit 1, or junk. It also has room for a token, which counts only if it verifies. The product of two elements keeps the first token. It joins two rows if their ends meet and they pass the merge test, and if the join makes a pass it stores that as a token. The unit is neutral, and every other product is junk.

A list of elements is *sound* if, with units dropped, it is a nonempty chain of rows that passes the merge test. Its ends, profile and weight are those of the chain. By completeness, and since a new node replaces at most three subtrees, we have the following.

**(J)** Multiplying neighbors in a sound list either gives a token, or keeps its soundness, ends and profile and does not lower its weight.

### Tapes

A tape adapts the LWE construction's hidden counter. Each digit is a noisy phase on a wheel, which we divide into four *arcs*, numbered 0 to 3. The digit is 1 on arcs 2 and 3. A step turns the wheel by between a quarter and a half. Either the arc rises, and the digit stores its data under a later key, that of the new arc, or the wheel passes zero and carries to the next digit.

A tape's keys come in this order. For $j=0,\ldots,\lambda-1$ there are a wheel key $`\mathsf{K}_j^0`$, a key $`\mathsf{K}_j^1`$, and keys $`\mathsf{K}_{j,a}^2`$ for $a=1,2,3$. Then come the keys $`\mathsf{K}_{j,a}^3`$, ordered by $j$ and then $a$, which hold the elements, and finally $`\mathsf{K}_{\top}^3`$.

The tape itself is a nested string $\Xi_0$. For $`j<\lambda`$, $\Xi_j=(\zeta_j,\Theta_j)$ consists of a wheel and a cell that contains the higher digits. Innermost is $`\Xi_{\lambda}`$, a cell under $`\mathsf{K}_{\top}^3`$ that holds an element $\mathsf{top}$.

**Reading a tape.** The arc is $a_j=\lfloor 4\operatorname{phase}(\zeta_j)/\mathsf{q}\rfloor$, and $`\mathsf{K}_j^1`$ opens $\Theta_j$ to a triple $(\mathsf{on},\Gamma,\mathsf{body})$. If $\mathsf{on}=1$ and $a_j\ge 1$, the digit is *on*: $`\mathsf{K}_{j,a_j}^2`$ opens $\mathsf{body}$ to $`\Xi_{j+1}`$, and $`\mathsf{K}_{j,a_j}^3`$ opens $\Gamma$ to an element $e_j$. Otherwise $`\Xi_{j+1}`$ is a prefix of $\mathsf{body}$, and $e_j=1$. The tape's *list* is $`e_0,\ldots,e_{\lambda-1},\mathsf{top}`$, and its counter is $\gamma=\sum_j 2^j[a_j\ge 2]$.

A token is *current* if it is $\gamma$ itself or lies in some $e_j$, and *old* if it lies in $\mathsf{top}$. The tape *holds* a token of either kind. It is *latched* if it has a current token, or an old one and $`\gamma<\gamma_0`$.

**A step by an element $e$** starts either from an input tape, whose values we mark with primes, or *fresh*. Both $e$ and the starting point are computed under earlier keys, so they stay hidden. Let $e^{+}$ be $e$, together with $\gamma'$ if that is a token.

The step cannot see where the carry will stop, so it prepares every outcome. The lowest digit whose arc rises keeps the input's higher digits and $\mathsf{top}'$, and discards what was prepared above it. So the new $`\Xi_{\lambda}`$ survives only in a fresh step, or if every digit carries. It packs $e$ if the step is fresh, and $`e^{+}e'_0\cdots e'_{\lambda-1}`$ otherwise. Then, for $j$ from $\lambda-1$ down to 0:

1. $\zeta_j$ copies $`\zeta'_j`$ shifted by $3\mathsf{q}/8$, or the phase $\mathsf{q}/8$ if the step is fresh.
2. For each arc $`a>a'_j`$, a cell $`M_{j,a}`$ under $`\mathsf{K}_{j,a}^2`$ packs $`\Xi'_{j+1}`$, and a cell $`\Gamma_{j,a}`$ under $`\mathsf{K}_{j,a}^3`$ packs $`e^{+}e'_0\cdots e'_j`$. For the other arcs, and in a fresh step, they pack zeros.
3. $\Theta_j$ packs $`(1,\Gamma_{j,a_j},M_{j,a_j})`$ if the step is not fresh and $`a_j>a'_j`$. Otherwise it packs $`(0,0,\Xi_{j+1})`$.

Only the two outermost strings, $\zeta_0$ and $\Theta_0$, use randomness. In Lemmas 7 to 9 the keys are real and $\eta=f(\gamma_0)$ with $\gamma_0\ge 1$, while the strings and the randomness are arbitrary.

**Lemma 7 (one step).**

1. A fresh step gives $\gamma=0$ and the list $1,\ldots,1,e$.
2. If $`\gamma'<\gamma_0`$, then for some $i$ the new list is $`1,\ldots,1,\,e^{+}e'_0\cdots e'_i,\,e'_{i+1},\ldots,\mathsf{top}'`$, and the new tape is latched or has $`\gamma<\gamma_0`$.
3. If the input is latched, or $e$ has a token, the new tape is latched.

*Proof.* Fresh phases lie in $[0,\mathsf{q}/4]$, which gives (1), and (3) for a fresh step. Otherwise each phase moves by between $\mathsf{q}/4$ and $\mathsf{q}/2$, so its arc either rises, or falls from at least 2 to below 2. Let $i$ be least with $`a_i>a'_i`$, and call the step a *wrap* if there is none. Below $i$ the digits are off, and have fallen from 1 to 0. Digit $i$ is on, and contains $`\Xi'_{i+1}`$. So $\gamma\le\gamma'+1$, and a wrap has $\gamma'=2^{\lambda}-1$ and $\gamma=0$.

In (2) there is therefore no wrap, and if $\gamma=\gamma_0$ the counter is a current token. In (3), a current token above $i$ stays where it is. Any other current token, or one in $e$, enters $e_i$, or at a wrap enters $\mathsf{top}$ with $\gamma=0$. An old token with $`\gamma'<\gamma_0`$ is covered by (2). ∎

### Stacks

A *stack* is $2\lambda$ tapes, its *tiers*, numbered from 0 in rising key order. A middle grows at both ends, so here each $e_j$ is a pair $(l_j,r_j)$, with the product $(l,r)(l',r')=(ll',r'r)$. A pair has room for one token, which passes to $\mathsf{top}$ at a wrap. Each $\mathsf{top}$ also has a bit that can mark its tier as *void*, and which is cleared at a wrap.

The stack's *height* $g$ is the least tier that holds a token or is not void, or $2\lambda$ if there is none. Its list $l_0,\ldots,\mathsf{top},\ldots,r_0$, of $2\lambda+1$ elements, is read at that tier.

We *form* $X\Lambda X'$ from two input stacks and an element $\Lambda$, tier by tier. An input is *live* at the tiers up to its height. Above that, the product of its list can be read from lower tiers, and we write $X$ or $X'$ for that product too. An input may also be *muted*, in which case it is never read or live, and counts as the unit.

- With two live inputs, the tier is fresh and void.
- With one, the tier steps from it, by $(1,\Lambda X')$ if it is the left input and by $(X\Lambda,1)$ if it is the right.
- With none, the tier is fresh with $X\Lambda X'$, and not void.

A stack is *tidy* if the tiers below $g$ have $`\gamma<\gamma_0`$, and tier $g$, if it exists, is latched or has $`\gamma<\gamma_0`$. It is *latched* if it is tidy and tier $g$ is latched.

**Lemma 8 (forming a stack).** Tidy inputs, of any height and latched or not, give a tidy output. Let their heights be $g_1\ge g_2$, counting a muted input as $-1$, and suppose that $`g^{*}=\max(g_1,g_2+1)<2\lambda`$. Then the output is latched, or it has height $`g^{*}`$ and a list obtained from the inputs' lists and $\Lambda$ by multiplying neighbors. Under the same condition on $`g^{*}`$, a token in $\Lambda$ latches the output.

*Proof.* The tiers up to $g_2$ are fresh and void. Those above, up to $g_1$, step from the higher input. By Lemma 7 each is latched, or has $`\gamma<\gamma_0`$ and keeps its $\mathsf{top}$, which is void below $g_1$. If $g_1=g_2$, the next tier, if there is one, is fresh and not void. Tier $g_2+1$ takes in $\Lambda$. ∎

### The scheme

A message consists of two vertices $s,t$ (never hubs) and the *fields* $`Y_0,\Phi_0,\Psi_0,Y_1,\ldots,Y_{\lambda},\Phi_{\lambda}`$, in key order. Before all their keys comes a secret $`\mathsf{sk}_0`$ of (Ch). *Layer* $k$ has a stack $Y_k$ for the middle, a tape $\Phi_k$ for the climb, and a mirror-image tape $\Psi_k$ for the descent.

**Reading a message.** Start with $\varphi_0=s$ and $\omega_0=t$, and go up through the layers. Each is *short*, meaning that the walk tops out there and nothing later is *used*, or *long*, in which case the next layer is reached.

- A layer $k\ge 1$ with $\varphi_k=\omega_k$ is *empty*, and nothing from $Y_k$ on is used. Below that hub's rank it is long, and the next layer is empty too. At that rank it is short.
- Otherwise $Y_k$ is used. The layer is short if $Y_k$ has height $`g<2\lambda`$ and a list that is sound from $\varphi_k$ to $\omega_k$, with no rank above $k$ and with weight at least $2^g$. Ranks are read on all entries of the merged profile.
- Otherwise the layer is long. If $\varphi_k$ has rank above $k$, then $`\varphi_{k+1}=\varphi_k`$. If not, $\Phi_k$ is used, and $`\varphi_{k+1}`$ is the end of its list. The same goes for $\Psi_k$ and $`\omega_{k+1}`$.

**Merging.** In a product, a field stands for the product of its list, or for the unit if it is unused. At a layer that both inputs reach, $\Lambda_k$ is the link from $\omega_k^L$ to $\varphi_k^R$. It is the unit if $\omega_k^L=\varphi_k^R$, which is how loops are dropped, and otherwise $`\Psi_{k-1}^L\Lambda_{k-1}\Phi_{k-1}^R`$. Each field of the output follows the first rule that applies.

1. *Token rule.* If an earlier field of an input, used or not, holds a token (for a stack, at its height), the field is fresh with that token.
2. If both inputs reach layer $k$, then $Y_k$ forms $Y_k^L\Lambda_kY_k^R$, with unused inputs muted. If $L$ is long there, $\Phi_k$ steps from $\Phi_k^L$ by 1. If only $R$ is, it steps by $Y_k^L\Lambda_k$, from $\Phi_k^R$, or fresh if that is unused. $\Psi_k$ is the mirror image.
3. If only one input reaches layer $k$, then $\Phi_k$ and $\Psi_k$ step from that input by 1, and $Y_k$ is formed from it with $\Lambda=1$ and the other input muted. A unary step has only such layers.
4. Every other field is fresh with the unit.

For example, let $L$ be a walk from $s$ to $m$ whose only hub is $u$, and $R$ a walk from $m$ to $t$ whose only hub is $v$, both of rank 1. The output takes the climb to $u$ from $L$, and the descent from $v$ from $R$. If $u=v$, layer 1 is empty, and the loop through $m$ is gone. Otherwise $Y_1$ is fresh with the link $\Lambda_1$ from $u$ to $v$. If we then append a walk whose only hub has rank 2, the old $Y_1$ and the new $\Lambda_1$ move into $\Phi_1$. The new $Y_1$ shows a rank above 1, so layer 1 becomes long.

**Sources and keys.** A source has strings $`\hat{\sigma}_0`$ with a signature on $`(s,t,\hat{\sigma}_0)`$. From them $`\mathsf{sk}_0`$ reads one part for $Y_0$, or two parts for $\Phi_0$ and $\Psi_0$, in which case $Y_0$ has the unit and layer 0 is long. All fields are fresh, and no tier is void. $\mathsf{Gen}$ makes all these keys uniform, draws a key of Theorem 2 and discards its secret, and draws $\eta$ independently of the uniform strings in PCD-2's parameters. Keys go in the index, and randomness in the local data.

$\mathsf{Sign}$, $\mathsf{Comp}$, $\mathsf{Vf}$, correctness and privacy are as in Section 4. Each tape shows two masked strings, which we replace in key order, so the mean distance from the fixed distribution is at most $(4\lambda^2+8\lambda+2)2^{-\kappa}$ plus that of PCD-2.

### The decider

A message is *good* if all used fields before its first latched field (used or not) pass a test. A stack must be tidy. A tape $\Phi_k$ must have $`\gamma<\gamma_0`$ and a sound list that leads from $\varphi_k$ to a hub of rank above $k$. That hub must fill both entries of the list's profile for every $j>k$ up to its own rank, and higher entries must be absent. The test for $\Psi_k$ is the mirror image.

So until a field is latched, $\varphi_k$ and $\omega_k$ have rank at least $k$. And since no rank exceeds $\lambda$, a good message whose layer $\lambda$ is long has a latched field by $`\Phi_{\lambda}`$.

**Lemma 9 (good messages stay good).** One or two good inputs give a good output.

*Proof.* Let $Z$ be the first field that is latched in an input, if any. Later fields of the output are latched, by the token rule and Lemma 7(3), and so are earlier ones at which that rule applies. For the remaining fields, what the circuits take from earlier fields has been tested and is free of tokens. The list of a long $Y_k$ is untested, but it feeds only $Y_k$. Products keep tokens, so if one appears in the list of a tidy stack, or of a tape with $`\gamma<\gamma_0`$, that field is latched.

By induction, $\Lambda_k$ is the unit, or has a token, or is a row between distinct ends that are its only profile points of rank at least $k$. Indeed, in $\Psi_k^L\Lambda_k\Phi_k^R$ only the outer ends exceed the rank of a meeting point, and they differ, so the merge tests pass.

We now go up through the layers. As long as the output is long and has no latched field, its $\varphi_k$ and $\omega_k$ are $\varphi_k^L$ and $\omega_k^R$, or those of the one input that reaches layer $k$. Its stacks are tidy by Lemma 8, which is all that is asked if $Z=Y_k$. So let $Z$ come after $Y_k$, and let the output's layer $k$ be nonempty.

Suppose that no input is long there. Then $Y_k^L\Lambda_kY_k^R$ has a token, or is sound with no rank above $k$. The inputs' heights are at most $2\lambda-2$, by the bound on weight, so $`g^{*}<2\lambda`$. At a tie their weights add, and if both inputs are muted then $\Lambda_k$ is not the unit, so the weight is at least $`2^{g^{*}}`$. By Lemma 8 and (J), the output is short or latched.

Suppose instead that some input is long. The output may still read as short, and then nothing more is asked. If it is long and uses $\Phi_k$, that field is fresh, or steps from a tape that is latched or has passed the test. At $k=\lambda$ it always steps from a latched one. The step is by 1, or by $Y_k^L\Lambda_k$, in which nothing to the left of a meeting point has a higher rank than that point, so the merge tests pass. By Lemma 7 and (J), $\Phi_k$ is latched or passes the test. The same goes for $\Psi_k$. ∎

### Unforgeability

As in Section 4, make $`\hat{\sigma}_0`$ uniform, and then an encryption of Theorem 2's signature, stored for repeated queries. It is encrypted under the public key of $`\mathsf{sk}_0`$, which is never shown. These steps cost $\varepsilon_R+\varepsilon_K+N\ell 2^{-\kappa}$. Make the keys of the tapes real, from the lowest up. There are $2\lambda^2+4\lambda+1$ tapes with $8\lambda+1$ keys each, so this costs at most $18\lambda^3\varepsilon_F$. Then set $\eta=f(\gamma_0)$ for a uniform $\gamma_0$, at a cost of $\varepsilon_f$. We have $\gamma_0\ge 1$ except with probability $2^{-\lambda}$.

The decider holds all the secrets and $\gamma_0\ge 1$. The sources that the signer issues are good, so by Lemma 9 a fault is a forgery under $\mathsf{vk}$. By Lemma 5, the adversary's message is good except with probability $`\varepsilon_P+\varepsilon_{\sigma}`$.

The keys do not contain $\gamma_0$. So if they open the message to a preimage of $\eta$, we have inverted $f$, which happens with probability at most $\varepsilon_f+2^{-\lambda}$. Otherwise a good forgery either holds a pass, or has no latched field. In the second case some layer is short, and its list and those of the used tapes, which are not all empty, chain from $s$ to $t$. Either way we obtain a false message of Section 3 with an accepting proof, and Claim (U) completes the proof. ∎

Correctness and privacy hold at every depth. The bound on forgery holds even if the randomness of signing and composing is repeated, public or chosen by the adversary, and even if the signer is cloned. Privacy needs fresh randomness and keys drawn by $\mathsf{Gen}$. A signer who plants keys and signatures as our reduction does cannot be detected, and can read vertices of the path from a composed signature.

## 6. Anchors: proof of Theorem 4

As in Section 4, the signer signs pseudorandom strings that only the proof turns into ciphertexts. This time the proof turns some of them into keys as well. Each signed edge gets a pseudorandom *tag* and its own block of keys, which can read whatever is encrypted under lower tags. A composed signature keeps only the highest tag that it has met, with that tag's block. We call the pair its *anchor*. Under those keys it stores a *front*, which leads up to the end of the anchor's edge, and a *back*, which leads on from there.

To compose, we *fold* the input with the lower tag into the front or back of the other. A fold may not write under a key that it reads, so the front and the back each run on a binary counter, like a tape of Section 5 but in the open. If the tags are equal, there is no lower input to fold. But then both walks pass through the same vertex, and we can simply drop the loop in between.

For example, sign $a\to b$, $b\to c$ and $c\to a$, and let the first have the highest tag. Its signature has the front $a\to b$ and an empty back. Appending $b\to c$ stores that edge as the back, under key 1 of the block. Appending $c\to a$ reads it, and stores $b\to c\to a$ under key 2. Composing the result with itself keeps the front of one copy and the back of the other, so the walk does not grow.

### Keys by tag

Write $\circ$ for $`\mathsf{Comp}_{\Sigma}`$ with its randomness fixed, and call an $\ell$-bit string *valid* for two ends if $`\mathsf{Vf}_{\Sigma}`$ accepts it. The letters introduced here are local to this section, and its ranks are not those of hubs.

A tag $\tau$ is a *prefix* of $3\lambda$ bits followed by a vertex name $v(\tau)$, so it has $n'=3\lambda+n$ bits. Tags label, from left to right, the leaves of a GGM tree, in which $f$ expands each node's seed into the seeds of its two children. Let $\Omega$ be the seed at the root, $`\Omega_{\tau}`$ the seed at leaf $\tau$, and $`\Omega_{<\tau}`$ the seeds at the left siblings of the path to that leaf. These at most $n'$ seeds yield $`\Omega_{\tau'}`$ and $`\Omega_{<\tau'}`$ for every $`\tau'<\tau`$.

The *true block* for $\tau$ has one key $`\mathsf{ek}_{\tau,i}`$ of (Ch) for each *rank* $i=1,\ldots,\lambda$, drawn by

```math
\mathsf{Key}(\Omega_{<\tau},\mathsf{sk}_{\tau,1},\ldots,\mathsf{sk}_{\tau,i-1}),
```

with the inputs padded to one length. Chain $i$ ends in $`\mathsf{sk}_{\tau,i}`$ and $`\mathsf{pk}_{\tau,i}`$. All the randomness is stretched from $`\Omega_{\tau}`$, starting with the secrets $`\mathsf{sk}_{\tau,i}`$. So a circuit evaluated under $`\mathsf{ek}_{\tau,i}`$ can decrypt the lower ranks of its own tag, and every rank of a lower tag.

### The scheme

The index is $`(\mathsf{tpk}_{\Sigma},\mathsf{vk},\eta)`$, where $`\eta\in\{0,1\}^{2\lambda}`$ sets a tripwire for the counters, as in Section 5. A message has ends $s,t$, an anchor, two $\lambda$-bit counters $`\gamma_{\Phi}`$ and $`\gamma_{\Psi}`$, and some *segments*. A segment shows two ends, a rank $i$, and a string of $\ell\kappa$ bits, which we *read* by decrypting with $`\mathsf{sk}_{\tau,i}`$.

A message is *in format* if $`\gamma_{\Phi}\ge 1`$ and its segments form a front and a back as follows. The front $\Phi$ has a segment of rank $i$ for each set bit $i$ of $`\gamma_{\Phi}`$, counting the lowest bit as 1, and their ends chain from $s$ to $v(\tau)$ with ranks rising. The back $\Psi$ does the same for $`\gamma_{\Psi}`$, from $v(\tau)$ to $t$ with ranks falling.

Let $`\gamma^{*}=2^{\lambda}-1`$, and let the inputs $L$ and $R$ have ends $(s,m)$ and $(m,t)$. There are four kinds of compliant tuple.

- A *source* is in format with counters $(1,0)$, so that $v(\tau)=t$, and comes with a signature under $\mathsf{vk}$ on the whole message.
- A *copy* applies if $\tau_L=\tau_R$. The output has the anchor and front of $L$, and the back of $R$.
- A *right fold* applies if $\tau_L>\tau_R$, provided that $`\gamma=\gamma_{\Psi}^L`$ has $`\gamma<\gamma^{*}`$ and $f(\gamma)\ne\eta$. Let $i$ be the lowest set bit of $\gamma+1$. The output is $L$ with $`\gamma_{\Psi}=\gamma+1`$, and with its last $i-1$ segments replaced by one of rank $i$ that ends at $t$. The new string is $`\mathsf{Ev}(\mathsf{ek}_{\tau_L,i},F)`$. The circuit $F$ derives the secrets of $\tau_R$ from $`\Omega_{<\tau_L}`$, reads the replaced segments and all of $R$, and applies $\circ$ from left to right, using the shown ends.
- A *left fold* is the mirror image. All of $L$ and the first $i-1$ segments of $\Phi_R$ go under $`\mathsf{ek}_{\tau_R,i}`$.

$\mathsf{Gen}$ draws $`\mathsf{tpk}_{\Sigma}`$ and discards its secret, draws $\mathsf{vk}$ and a uniform $\eta$, and then takes $\mathsf{pp}$ from PCD-1. $\mathsf{Sign}$ takes a source's prefix, block and string from $\mathsf{PRF}(s,t)$, signs the message and runs $\mathsf{P}$. A signature on $(s,t)$ is a proved message in format, with those ends and both counters below $`\gamma^{*}`$. There are also two kinds of pass: a preimage of $\eta$, and a proved message with a counter equal to $`\gamma^{*}`$.

$\mathsf{Comp}$ copies an input that is a pass, outputs $\gamma$ if $f(\gamma)=\eta$ blocks its fold, and otherwise runs $\mathsf{P}$. The scheme is correct because one kind of merge always applies, each keeps the format, and $\mathsf{Ev}$ is defined even on blocks that are not true.

The sizes can be fixed one after another. The depth $\delta$ of the chains comes first, and must cover $n'$ steps in the tree, the stretch as far as the secrets, decryption, and $3\lambda$ runs of $\circ$. It determines the sizes of blocks, then of messages, and then of the deciders below, which gives $\bar{s}$.

### Planting

First make the PRF random, at a cost of $\varepsilon_R$. We want to reach the *planted* game, which draws a fresh $\Omega$. There $\mathsf{Sign}$ uses the true block and the string $`\mathsf{Enc}(\mathsf{pk}_{\tau,1},\mathsf{Sign}_{\Sigma}(s,t))`$, stored for repeated queries, and never shows $`\mathsf{pk}_{\tau,1}`$. We work backward from that game, and run $`\mathsf{Sign}_{\Sigma}`$ on each new query in every hybrid.

Draw the $N$ prefixes in advance. They are distinct except with probability $2^{-\lambda}$, so they fix the order of the tags before the adversary chooses any name. Now make the blocks and strings uniform one at a time, from the highest prefix down.

When all those above $\tau$ are uniform, the run uses $\Omega$ only through $`\Omega_{<\tau}`$ and $`\Omega_{\tau}`$. These become uniform in $n'$ hybrids, along the prefix and then along the name, which is known before any seed below the prefix is needed. Make the stretch of $`\Omega_{\tau}`$ uniform too. Apply (Ch) to the ranks $i=\lambda,\ldots,1$ in turn, so that nothing else uses $`\mathsf{sk}_{\tau,i}`$ when its turn comes. Then apply the leftover hash lemma to the string, and undo the $n'$ hybrids. Winning can be read off the output and the log, so its probability moves in all by at most

```math
\varepsilon_1=N\big((2n'+1)\varepsilon_f+\lambda\varepsilon_K+\ell 2^{-\kappa}\big)+2^{-\lambda}.\tag{1}
```

### Unforgeability

Passes are hard to find in the planted game. A uniform $\eta$ has a preimage with probability at most $2^{-\lambda}$. For the other kind of pass, put $\eta=f(\gamma_0)$ for a random $\gamma_0$, which has $`1\le\gamma_0<\gamma^{*}`$ except with probability $2^{1-\lambda}$. The decider that asks for both counters to be at most $\gamma_0$ has no fault, since sources start at $(1,0)$, and a merge either copies a counter or raises it by 1 from a value other than $\gamma_0$. So Lemma 5 applies.

For all other forgeries, let the decider hold $\Omega$ and $`\mathsf{tpk}_{\Sigma}`$. A message is good if it is in format, its block is true for its tag, and each segment reads as a string that is valid for the segment's ends. In a copy of good inputs, every string reads as before. In a fold the ends meet, so by (Ch) and the correctness of $\Sigma$ the new segment is valid. The signer signs only good messages, so a fault is a forgery under $\mathsf{vk}$. By Lemma 5 again, an accepted output is a good message, and no pass, except with probability

```math
\varepsilon_0=2\varepsilon_P+\varepsilon_{\sigma}+\varepsilon_f+3\cdot 2^{-\lambda}.\tag{2}
```

A good forgery has at least one segment. Reading its segments and applying $\circ$ in the clear gives a forgery for $\Sigma$. ∎

The scheme is far from private, since a signature shows its anchor, its counters and up to $2\lambda$ vertices. And $2^{\lambda}-2$ folds in a row can take an honest signature to a pass.

## 7. Without a signer: landmarks

So far the signer has helped us, by attaching hubs or tags to the edges. This section and the next ask what can be done with bare edges. An edge is now a triple $(u,v,d)$, which is *valid* if it satisfies a fixed relation.

An adversary proves that a walk of valid edges leads from $s$ to $t$. Afterward we learn a set $S$ of at most $w$ vertices that does not contain $t$. The walk must have an edge that leads from $`S\cup\{s\}`$ to a vertex outside $S$, and we want to find one. For instance, $d$ might be an ordinary signature on $(u,v)$, and $S$ the set that queried edges reach from $s$. The edge that we want is then a forgery.

The walk may be exponentially long, so we cannot guess a position in it. It would be enough to carry an encrypted list of the first $w+1$ distinct vertices at which it arrives, each with the edge that led there. But we want one proof system for every $w$, so the list has room for only $c=5\lambda^2$ entries.

The idea is to list only *landmarks*, the members of a hidden random set so sparse that few of them lie in $S$. Then the list does not fill up before the first landmark $y$ outside $S$. Let $x$ be the last landmark that the walk left before reaching $y$, and let the ends of the walk stand in for missing landmarks. The stretch from $x$ to $y$ has an edge of the kind that we want, and no landmark in its interior. So we can ask for a list of that stretch alone, with landmarks $\lambda$ times as dense, and this list is unlikely to fill up either. After about $`\log_{\lambda}w`$ rounds every vertex is a landmark, and the list shows the edge.

For example, let $`S=\{1,2,3\}`$, and let 2 and 5 be the landmarks on the walk

```math
1\to\mathbf{2}\to 3\to 1\to\mathbf{2}\to 3\to 4\to\mathbf{5}\to 6.
```

The list shows 2 and then 5, and records that 2 was the last landmark before 5. So we narrow the walk to $2\to 3\to 4\to 5$. If every vertex is now a landmark, the next list shows 3, 4 and 5, and the entry for 4 holds the edge $3\to 4$.

### Queries and states

A *query* $Q$ of depth $j$ names a set $H$ of landmarks, and $j$ *cuts*, which are pairs of sets $(\alpha_i,\beta_i)$. The cuts narrow a walk $W_0$ from $s_0=s$ to $t_0=t$, one after another. Cut $i$ keeps a stretch $W_i$ of $`W_{i-1}`$, with ends $s_i$ and $t_i$. The stretch ends at the first arrival in $\beta_i$, and starts at the last departure from $\alpha_i$ before that end. The flags $`\mathsf{cl}_i`$ (for closed) and $`\mathsf{has}_i`$ record whether there is such an arrival and such a departure. Where there is none, the old end stays.

The *state* of the walk has three parts.

- For each cut, it holds $`(\mathsf{cl}_i,\mathsf{has}_i,s_i,t_i)`$.
- It holds $\mathsf{last}$, the last landmark from which $W_j$ departs, or None.
- It *lists* the first $c$ distinct landmarks $y$ at which $W_j$ arrives. The entry for $y$ holds the edge of that arrival, and the last landmark $x$ from which $W_j$ had departed by then, or None. With $c$ entries the state is *full*.

This code computes the state of an edge, and joins the states of two walks that meet.

```python
def edge(Q, u, v, d):
    cut = [(v in be, u in al, u, v) for al, be in Q.cuts]
    x = u if u in Q.H else None
    return cut, x, [(v, (u, v, d), x)] if v in Q.H else []

def join(L, R):
    cut = []
    for i, (l, r) in enumerate(zip(L[0], R[0])):
        if l[0]: return cut + L[0][i:], L[1], L[2]  # the stretch ends in L
        if r[1]: return cut + R[0][i:], R[1], R[2]  # the stretch starts in R
        cut.append((r[0], l[1], l[2], r[3]))
    old = [y for y, e, x in L[2]]
    new = [(y, e, L[1] if x is None else x)
           for y, e, x in R[2] if y not in old]
    return cut, L[1] if R[1] is None else R[1], (L[2] + new)[:c]
```

We fix an encoding in which, given $Q$, every string parses as a state. Encodings are padded with zeros to depth $\lceil\lambda/\log_2\lambda\rceil$, and the circuits read $j$ from $Q$, so that one size serves every $w\le 2^{\lambda}$.

### The test

A decider cannot ask whether a state comes from a real walk. It asks instead for three local conditions, which are all that we will need. The first two concern a state under $Q$, for ends $(s_0,t_0)$.

**K1 (the ends).** For each cut, $s_i\in\alpha_i$ if $`\mathsf{has}_i`$ is set, and $`s_i=s_{i-1}`$ if not. Likewise $t_i\in\beta_i$ if $`\mathsf{cl}_i`$ is set, and $`t_i=t_{i-1}`$ if not.

**K2 (the list).** The listed vertices are distinct landmarks. Each entry's edge is valid and ends at $y$, and if it starts at a landmark, that landmark is $x$. Each $x$, and also $\mathsf{last}$, is a landmark or None, and can be None only if $s_j\notin H$. Each $x$ is None, $s_j$ or listed earlier. If the state is not full, then $\mathsf{last}$ is None, $s_j$ or listed, and $t_j$ is listed if it is a landmark.

The third ties one round to the next. A query $Q'$ *extends* $Q$ if it has the cuts of $Q$, one more cut $(\alpha,\beta)$ with $\alpha,\beta\subseteq H$, and any landmarks $H'$. Let $X$ be a state under $Q$, and $Y$ a state under $Q'$. A *hit* is a vertex in $\beta$ that $X$ lists.

**K3 (the new cut).** $X$ and $Y$ agree on the first $j$ cuts. If $X$ is full and has no hit, nothing more is asked. Otherwise $`\mathsf{cl}_{j+1}`$ is set exactly if there is a hit, and $`t_{j+1}`$ is then the first hit. Take $x$ from that hit's entry, or let it be the $\mathsf{last}$ of $X$ if there is no hit. If $x$ is a vertex outside $\alpha$, nothing more is asked. Otherwise $`\mathsf{has}_{j+1}`$ is set exactly if $x$ is a vertex, and then $`s_{j+1}=x`$. Finally, whether $x$ lies in $\alpha$ or is None, $Y$ lists no member of $H$ other than $`t_{j+1}`$.

The *test* for one state is K1 and K2. For a pair $X,Y$ it is K1 and K2 for each, and K3. These are the functions `one` and `two` in [the code](../../code/signing/directed-transitive-signatures/registers.py).

**Lemma 10 (joins keep the test).** The states of a valid edge pass the test for its ends. If states pass for $(s,m)$ and for $(m,t)$, their joins pass for $(s,t)$.

*Proof.* For edges this is direct, since $\alpha,\beta\subseteq H$ and $c>1$. In a join, call depth $i$ *joined* if the loop gets past it without returning.

*K1.* While depths are joined, $L$ lacks $`\mathsf{cl}_i`$ and $R$ lacks $`\mathsf{has}_i`$. So $t_i^L=s_i^R=m$, and the output has ends $(s_i^L,t_i^R)$. If the loop returns the rest of $L$ at depth $i$, then $t_i\in\beta_i$, and $s_i$ lies in $\alpha_i$ or equals $`s_{i-1}^L`$. Everything deeper passes K1 and K2 as it did in $L$. Returning the rest of $R$ is symmetric.

*K2.* We may now assume that all depths are joined. The entries of $L$ pass as before. An entry of $R$ survives only if $L$ is not full. In that case $L$ lists $m$ if $m\in H$, and $\mathsf{last}^L$ is None, $s_j$ or listed. The entry's $x$ is of one of three kinds. It may be listed earlier in $R$, and so earlier in the output. It may be $m\in H$, which $L$ lists. Or it may be None, in which case the edge starts outside $H$, and the replacement $\mathsf{last}^L$ passes.

The output's $\mathsf{last}$ is a landmark or is $\mathsf{last}^L$, so it is None only if $s_j\notin H$. If the output is not full, then neither input is, and the list was not truncated. So $t_j$ is listed if it is a landmark, and $\mathsf{last}$ is of one of the same three kinds.

*K3.* Let $X$ and $Y$ be the two joins. Their inputs agree on the first $j$ cuts, so both loops take the same route, and if they return by depth $j$ then everything is inherited from one side. Suppose that they do not. If $X_L$ has a hit, then $X$ has the same first hit, and $Y_L$ has $`\mathsf{cl}_{j+1}`$, so $Y$ is $Y_L$ from depth $j+1$ on. If $X_L$ is full without a hit, so is $X$, and nothing more is asked.

Otherwise $Y_L$ lacks $`\mathsf{cl}_{j+1}`$, so $Y$ takes $`\mathsf{cl}_{j+1}`$ and $`t_{j+1}`$ from $Y_R$. If $X$ has a hit, its first is the first of $X_R$. If $X$ has none and is not full, the same holds for $X_R$. So the conditions on $`\mathsf{cl}_{j+1}`$ and $`t_{j+1}`$ hold.

Let $x_R$ be the $x$ that K3 takes for the right input. If it is a vertex, then $x=x_R$. Outside $\alpha$ nothing more is asked, and inside $\alpha$ the flag $`\mathsf{has}_{j+1}`$ is set in $Y_R$, so $Y$ is $Y_R$ from depth $j+1$ on. If $x_R$ is None, then $Y_R$ lacks that flag, and $m\notin H$ by K2. Depth $j+1$ is joined, and $x$, $`\mathsf{has}_{j+1}`$ and $`s_{j+1}`$ are those of the left input. If more is asked, the only member of $H$ that $Y_L$ could list is $`t_{j+1}^L=m`$, so it lists none, and $Y_R$ adds at most $`t_{j+1}`$. ∎

## 8. The cut theorem

Two things stand between this idea and a reduction. The reduction must choose its queries before the adversary runs, so it cannot name $x$ and $y$. It guesses instead, by drawing sets $\alpha$ and $\beta$ that single them out with a small but noticeable probability. And the adversary must not learn the queries. So they are encrypted in two slots that take turns, as in Section 3. While one slot holds this round's query, the other receives the next round's, and K3 carries our progress from the first to the second.

We state what is needed as a *two-slot game*. The game is played in a *world* $(Q,Q')$, where each entry is a planted query or $\bot$ for null, and the two slots may come in either order. The adversary outputs $s$, $t$ and a string, which is accepted or not. A polynomial-size circuit maps this output and the log of any oracle calls to a set $S$ of at most $w$ vertices, where $\lambda\le w\le 2^{\lambda}$. The adversary *wins* if its output is accepted and $t\notin S$. A planted slot has a secret, which maps the output to a state. We require two properties, whose errors are not those of Section 6.

- **(Inv)** In a world with one query, or with a query and an extension of it, the probability that the output is accepted but fails the test for $(s,t)$ is at most $\varepsilon_0$.
- **(NS)** For all fixed queries, making a slot null changes by at most $\varepsilon_1$ the probability of any efficient event that may read the output, the log and the other slot's secret, but not this slot's.

### The queries

We use $r=\lceil\log_2 w/\log_2\lambda\rceil$ rounds, and put $\theta=1/(32c(r+1)^2)$. The loss will be

```math
\theta^{-r}\le(\lambda w)^2\big(160(r+1)^2\big)^r,
```

which is $(\lambda w)^{2+o(1)}$ for each polynomial $w$.

Landmarks come in nested *families* $T_0^i\subseteq\cdots\subseteq T_r^i$ of rising density. We want to argue that a stretch which avoids the sparser set has few members of the denser one, and for that the query must not reveal which of them belong to the sparser. But a cut has to name its sets. So each round uses up at most two families, and we start with $2r+1$.

For $1\le i\le 2r+1$ and $1\le l\le r$, draw an independent key $\psi_l^i$ for a $c$-wise independent map from vertices to bits, which is 1 with probability $1/\lambda$. Let $T_j^i$ be the set of vertices on which $\psi_l^i$ is 1 for all $l>j$, so that $T_r^i$ is everything, and put $T_j^0=\emptyset$. The families still in use after $j$ rounds form the set $I_j$, starting from $`I_0=\{1,\ldots,2r+1\}`$, and the landmarks are $`H_j=\bigcup_{i\in I_j}T_j^i`$.

Round $j+1$ draws $a$ and $b$ uniformly from $`I_j\cup\{0\}`$, and a pairwise independent set $\beta'$ whose density is above $1/(4c)$ and at most $1/(2c)$. It puts

```math
\alpha_{j+1}=T_j^a,\qquad\beta_{j+1}=T_j^b\cap\beta',\qquad I_{j+1}=I_j\setminus\{a,b\}.
```

The query $Q_j$ holds $j$, $I_j$, the keys of its cuts, and the $\psi_l^i$ with $i\in I_j$ and $l>j$, all as independent strings, and nothing else. That takes $O(r^2cn)$ bits. So $`Q_{j+1}`$, which goes in the other slot, extends $Q_j$ and is a function of $(Q_j,a,b,\beta')$, but it lacks $`\psi_{j+1}^i`$ for every $`i\in I_{j+1}`$.

**Theorem 11 (the cut theorem).** In a two-slot game with (Inv) and (NS), let $p$ be the probability of a win in the world $(\bot,\bot)$. Let $`p^{*}`$ be the probability, with $Q_r$ planted alone, of a win whose state lists a valid edge from $`S\cup\{s\}`$ to a vertex outside $S$. Then

```math
p\le\theta^{-r}(p^{*}+3\varepsilon),\qquad\text{where }\varepsilon=\varepsilon_0+2\varepsilon_1+2^{-6\lambda}.
```

*Proof.* Call a vertex *in* if it lies in $`S\cup\{s\}`$, and *out* if it lies outside $S$, so that a vertex that is not out is in. For the state under $Q_j$, let $E_j$ be the event that the adversary wins, $s_j$ is in, $t_j$ is out, and the state either is not full or lists an out vertex. Let $p_j$ be its probability with $Q_j$ planted alone.

*The start.* In the world $(\bot,\bot)$, the set $S$ is independent of $H_0$, a $c$-wise independent set of density at most $(2r+1)/w$. The two share $c$ vertices with probability at most $(2r+1)^c/c!\le 2^{-6\lambda}$. A win in which they share fewer is an event that reads no secret, so planting $Q_0$ costs $\varepsilon_1$, and asking for the test costs $\varepsilon_0$. By K2, a full list with no out vertex would show $c$ shared vertices. So $p_0\ge p-\varepsilon$.

*A round.* Suppose that $E_j$, K1 and K2 hold. Let $y$ be the first out vertex in the list, and take $x$ from its entry. If there is none, the state is not full, and we let $y$ be None and $x=\mathsf{last}$. By K2, if $x$ is not None then it lies in $H_j$, and it is $s_j$ or a listed vertex that is not out. So it is in.

We say that the guess is *right* if $a$ and $b$ are the first families in $I_j$ whose $T_j^i$ contain $x$ and $y$ respectively, or 0 for None, and $\beta'$ contains $y$, if there is one, and no other listed vertex. We also count it as right if K1 or K2 fails. In the world $(Q_j,\bot)$ the run is independent of $a$, $b$ and $\beta'$, so the guess is right with probability at least

```math
\frac{1}{(2r+2)^2}\cdot\frac{1}{4c}\cdot\frac{1}{2}=\theta.
```

Now plant $`Q_{j+1}`$. This costs $\varepsilon_1$, since $E_j$ and the guess can be checked with the first slot's secret, and asking for the test costs $\varepsilon_0$. There is no hit other than $y$, so K3 takes our $x$. By K3 and K1, $`t_{j+1}`$ is $y$, or $t_j$ if $y$ is None, and $`s_{j+1}`$ is $x$, or $s_j$ if $x$ is None. Moreover the second list meets $H_j$ at most in $`t_{j+1}`$. So either $`E_{j+1}`$ holds, or we have a *miss*: the second list has $c$ distinct members of $`H_{j+1}`$, and all those other than $`t_{j+1}`$ lie outside $H_j$.

The union of these two events reads only the second slot's secret, so making the first slot null costs another $\varepsilon_1$. In a miss, take each of those vertices $v$, and the first $`i\in I_{j+1}`$ with $`v\in T_{j+1}^i`$, which $`Q_{j+1}`$ determines. Then $`\psi_{j+1}^i(v)=0`$. But in the world $`(\bot,Q_{j+1})`$ these keys are independent of the run, so a miss has probability at most $(1-1/\lambda)^{c-1}\le 2^{-6\lambda}$. Hence $`p_{j+1}\ge\theta p_j-\varepsilon`$, and $p_r\ge\theta^rp-2\varepsilon$.

*The end.* Some family remains in $I_r$, so every vertex is a landmark. Given $E_r$ and K2, the list has a first out vertex $y$, because a state that is not full lists $t_r$. Its edge is valid and starts at $x$, which is in. So $`p^{*}\ge p_r-\varepsilon_0`$. ∎

### Merging paths

It remains to build the game. Take the predicate whose messages are pairs $(s,t)$, whose sources are valid edges, and whose merges derive $(s,t)$ from $(s,m)$ and $(m,t)$. The definitions cited below are those of [the fault-extraction page](../recursion/fault-extracting-pcd.md).

**Corollary 12 (merging paths).** In each of two settings, this predicate has a PCD system that meets the hypotheses of Theorem 11 and does not depend on $w$. Its setup is trusted. Here $\varepsilon_0=\varepsilon_P$, and $\varepsilon_1$ is one IND-CPA advantage (Definition 9 or 27) for each bit of a query and each block in which it is encrypted.

- **(a) Any depth.** Assume LWE, and a homomorphic encryption scheme as in Definition 9, whose gates are correct on all strings, except that it need not publish an encryption of its own secret. Our only instance, (Ci), does publish one.
- **(b) Depth fixed at setup.** Assume only LWE. Messages show heights of at most $D$, which rise from inputs to output (Definition 8). The proof length is polylogarithmic in $D$, while the parameters and running times grow with it.

Consider a polynomial-size decider that ignores heights, and for which a polynomial-size circuit lists, for each $s$, all the good pairs $(s,x)$, at most $w\ge\lambda$ of them. If $w$ is polynomial, the system has fault extraction for this decider with loss $\theta^{-r}$ (Definition 7), where $`\mathsf{Gen}^*`$ reads $r$. That is, proving a bad message is at most $\theta^{-r}$ times as likely as having a fault extracted, up to a negligible term.

*Proof.* The index gains two keys, or in (b) two chains of $D$ blocks, with encryptions of the null query. Each message gains two strings, which evaluate `edge` and `join` under these keys, and in (b) unary steps raise the inputs of a merge to a common level. PCD-1 proves these steps. So does Theorem 18 of that page over (Ci), or in (b) its Theorem 34, with an index and a decider for each height. By Lemma 10, the decider that decrypts the strings and applies the test has no fault, so Lemma 5 gives (Inv). IND-CPA security gives (NS).

For the last claim, let $S$ be the set of $x$ for which $(s,x)$ is good. Theorem 11 finds an edge $(x,y)$ with $`x\in S\cup\{s\}`$ and $(s,y)$ bad. If the edge is bad, its source is a fault. Otherwise $x\ne s$, and the merge of $(s,x)$ and $(x,y)$ is a fault. ∎

When the decider's size $\bar{s}$ is fixed at setup, PCD-1 already extracts a fault from an adversary's proof of a bad message, except with negligible probability. What we gain is one system for all $w$. Whether that is possible for general predicates with polynomially many messages is among the questions left open in Section 9 of [the LWE construction](../recursion/lwe-proof-carrying-data.md).

## 9. Comparisons, limits and open problems

### Other schemes and notions

The table compares earlier schemes with our notion, by their features only. We offer two rows without proof: the first, which is the obvious scheme, and the fifth, which is our reading of two general frameworks.

| Approach | What it gives | What we ask beyond that |
|-|-|-|
| Lists of signed edges with loops erased, from one-way functions | Any directed graph | Fixed length, unless $N$ is bounded at setup; privacy |
| [Bellare and Neven](https://eprint.iacr.org/2004/215) | Undirected graphs | Directed edges |
| [Xu, Chang and Zhou](https://eprint.iacr.org/2009/209), and [Camacho and Hevia](https://eprint.iacr.org/2011/438), after [Yi](https://doi.org/10.1007/11967668_9) (2007) and [Neven](https://doi.org/10.1016/j.tcs.2008.01.042) (2008) | Directed trees | Other graphs; stateless signing |
| [Altuğ and Chen](https://eprint.iacr.org/2018/926) (Sections 1 and 6), from groups with infeasible inversion | Acyclic graphs | Cycles; fixed length under further composition; for their concrete scheme, stateless signing |
| The malleable SNARKs of [Chakraborty et al.](https://eprint.iacr.org/2025/311), from SNARKs and adversarial one-way functions; the operational signatures of [Backes et al.](https://eprint.iacr.org/2014/820), from obfuscation and random oracles | Our notion, with privacy, as a special case | A proof from falsifiable assumptions alone |
| The homomorphic signatures of [Gay and Ursu](https://eprint.iacr.org/2023/1818), [Afshar, Cheng and Goyal](https://eprint.iacr.org/2024/931), and [Fiore and Tucker](https://eprint.iacr.org/2022/1393) | Any program | A verifier that is given neither the program nor the labels of its inputs |

[Camacho](https://eprint.iacr.org/2011/439) states the existence of directed transitive signatures as an open problem. Our theorems concern the notion of Section 2, and other definitions ask for more. Bellare and Neven's Definition 2.1, for undirected graphs, asks that a composed signature be the very string that the signer would produce. Ours are only samples from nearly the same distribution.

Another definition comes from [Hohenberger's thesis](https://dspace.mit.edu/handle/1721.1/87357) (2003). By the account of [Altuğ and Chen](https://eprint.iacr.org/2018/926), this thesis and Molnar's began the search for *groups with infeasible inversion*, where elements are easy to multiply and hard to invert. Hohenberger shows that directed transitive signatures imply such a group. As Altuğ and Chen explain (Section 6.2), the definition in that thesis asks that composed signatures be indistinguishable from signed ones, which Theorems 1 and 3 achieve. But it also composes edges that are not consecutive, whereas our signatures belong to pairs $(s,t)$ and compose on matching ends only. We derive no group, and how the implication bears on our notion is open. Altuğ and Chen name one candidate group before their own, from the self-bilinear maps of [Yamakawa, Yamada, Hanaoka and Kunihiro](https://eprint.iacr.org/2015/128), under factoring and indistinguishability obfuscation. Signatures built on it grow under composition, as theirs do.

[Ahn et al.](https://eprint.iacr.org/2011/096) (Definition 2.3) ask for a stronger unforgeability, in which someone who is shown only a composed signature must be unable to sign the edges behind it. The scheme of Theorem 2 fails this, since it shows its end leaves, and a plain edge among them is a signature in its own right. Theorem 4 says nothing about it. For Theorems 1 and 3 we have a sketch: privacy lets us replace each composed signature by a fresh one, as in Appendix A of that paper, which brings us back to the game of Section 2.

### Assumptions and sizes

Throughout, the setup is trusted and there is one honest signer. The proofs of Theorems 1, 3 and 4 plant values in the uniform strings of $\mathsf{tpk}$, so they cover expanding those strings from a public seed only if a programmable random oracle does the expansion. If the keys, or the randomness of each call, are stretched from a fresh secret seed, the proofs give privacy only against efficient adversaries who lack the seed.

Base LWE is a family of assumptions, which we use in dimension $\lambda$, in larger dimensions for the cells, and at a fixed root of $\lambda$ for the generator $f$. These dimensions are polynomially related, so polynomial hardness covers them all. Here $\lambda$ is the dimension of base LWE, and not a security level.

To see how far the schemes are from practice, put $\lambda=128$ and $N=w=2^{20}$. [We compute](../../code/signing/directed-transitive-signatures/prices.py) a loss of $2^{90}$ for Theorem 2, and $2^{76}$ for Theorem 11. At $N=2^{30}$ and $w=2^{29}$, both exceed $2^{128}$. The planting in (1) loses only $N\operatorname{poly}(\lambda,n)$. But even for a small predicate, a proof of PCD-1 has more than $2^{234}$ bits, and its reduction to base LWE loses a factor above $2^{234}$, by Section 8 of [the LWE construction](../recursion/lwe-proof-carrying-data.md).

Base LWE in dimension $\lambda$ also costs far less than $2^{\lambda}$ to attack. By the same section, it reaches the [block size](../../conventions.md#lattices) 624 of ML-DSA-65, a cost of $2^{182}$, only near $\lambda=2{,}760$. The loss of Theorem 2 reaches that cost near $N=2^{43}$. At that $\lambda$ a proof of PCD-1 or PCD-2 has more than $2^{324}$ bits, and a reduction must read it, so the bounds of Theorems 1, 3 and 4 are still void.

[A count from the formulas](../../code/signing/directed-transitive-signatures/key_sizes.py) shows that at $\lambda=128$ the predicates are too large as well. The predicate of Theorem 1 reads the keys of the cells, with a wire for each bit, and a single key has over $2^{149}$ bits. One $\mathsf{Boot}$ fills a table of $`qn_{\mathrm{s}}`$ entries, where $`n_{\mathrm{s}}=\lambda\log_2q`$. Each entry is the product of a matrix of $(\lambda+1)\kappa\log_2q$ bits with a vector of bits. At one gate for each bit of the matrix, that makes $2^{79}$ wires. Applied to the scheme of Theorem 2, whose composition bootstraps, Theorems 3 and 4 run at least one $\mathsf{Boot}$ for each of these gates, which makes $2^{158}$ wires. Both predicates are beyond the $2^{128}$ at which PCD-1 and PCD-2 fall back on the empty proof.

### Quantum adversaries

Our reductions run the adversary once and never rewind it, so they also work for a *quantum adversary*. By this we mean a polynomial-size quantum circuit with classical input, output and oracle queries, and with an advice state that depends only on $\lambda$. The queries must be classical, because unforgeability is defined by the log, and the reductions store their answers for repeated queries.

**Proposition (quantum adversaries).** Take the following against quantum adversaries: the LWE assumptions, circular LWE where a result assumes it, $`\mathsf{Adv}_{\Sigma}`$, the IND-CPA security of the scheme in Corollary 12(a), the errors $\varepsilon_f$, $\varepsilon_R$ and $`\varepsilon_{\sigma}`$, and the errors of the batch argument and the correlation-intractable hash. Assume that these errors are negligible. Then Lemma 5, Theorems 1 to 4, the acyclic case and Corollary 12 hold against quantum adversaries, with the same bounds. Theorem 11 holds for every quantum adversary that meets (Inv) and (NS).

*Proof.* The tools of Section 2 and the cells of Section 5 carry over by Proposition 51 of [the fault-extraction page](../recursion/fault-extracting-pcd.md), and by the proposition in Section 11 of [the LWE construction](../recursion/lwe-proof-carrying-data.md), which also treats the generator inside PCD-1 and PCD-2. Correctness and Lemmas 6 to 10 are statements about all strings, and privacy is statistical. In Lemma 5 the oracle is a classical program, so for a fixed triple the run and its test form one quantum adversary.

Each remaining step swaps one key, PRF, generator output or encrypted query, applies Lemma 5 or the leftover hash lemma, or outputs a forgery. Its reduction answers queries as they come, and runs the adversary on one copy of the advice. It decides its event by a classical circuit, from the log, the output and the secrets that it drew. Finally, values that are not planted enter neither the input nor the advice, so they are independent of the run. These are $\pi_l$ in Claim (U), and $H_0$, $a$, $b$, $\beta'$ and $`\psi_{j+1}^i`$ in Theorem 11, whose proof uses nothing else besides (Inv), (NS) and the test. ∎

### Open problems

- Can Corollary 12(a) be had from LWE alone, that is, from the first two of our four assumptions?
- Can privacy be had from those two?
- Do falsifiable assumptions give a stateless scheme without homomorphic encryption?
- Do they give a stateless scheme with no key cycle, and also with no pass or simulation trapdoor?
- Can composed signatures be identical to fresh ones, outside ideal models?

## 10. Related techniques and tests

The closest work is that of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), who merge proofs for languages that a trapdoor decides. Their applications to CCA1-secure homomorphic encryption and to multi-hop aggregate signatures (Theorems 1.4 and 1.6) use ideas related to those of our Sections 3 and 4. Our two slots, null queries and lists of first hits come from Section 10 of [the LWE construction](../recursion/lwe-proof-carrying-data.md), which follows their Section 1.2. [Paneth and Pass](https://eprint.iacr.org/2026/662) (Section 1.2) alternate two keys to descend a tree of merges, and [Naor, Paneth and Rothblum](https://eprint.iacr.org/2019/1407) update the encrypted answers to hidden queries at each step. Much as in Section 4, the signatures of [Gay and Ursu](https://eprint.iacr.org/2023/1818) carry ciphertexts that each step evaluates, and that encrypt the signed data only in the security proof. Hubs resemble the node certificates in [Bellare and Neven](https://eprint.iacr.org/2004/215), and sampling landmarks is a standard technique for graphs.

Section 6 delegates a range of GGM keys, as [Kiayias, Papadopoulos, Triandopoulos and Zacharias](https://eprint.iacr.org/2013/379) do. The adaptive security of such keys is studied by [Fuchsbauer, Konstantinov, Pietrzak and Rao](https://eprint.iacr.org/2014/416), [Jafargholi et al.](https://eprint.iacr.org/2017/515), and [Kamath, Klein, Pietrzak and Walter](https://eprint.iacr.org/2021/059). Keys ordered by level appear in [Xie and Xue](https://eprint.iacr.org/2014/420), [Canetti, Lin, Tessaro and Vaikuntanathan](https://eprint.iacr.org/2014/882), and [Gay and Ursu](https://eprint.iacr.org/2023/1818). Our counters cut a walk into segments much as [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) and [Paneth and Pass](https://eprint.iacr.org/2023/1394) cut a long computation.

We tested the combinatorial parts in [plaintext models](../../code/signing/directed-transitive-signatures): composition in Section 3, Lemmas 7 to 9, the merges of Section 6 and the joins of Section 7. They show no failures, on honest or malicious inputs. The models use small ranks and short counters, and replace encryption and proofs by ideal objects. The code's README lists the rules whose removal makes a test fail, and six details on which no test depends.
