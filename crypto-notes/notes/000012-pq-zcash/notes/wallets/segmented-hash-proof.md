# Two owners can fill one hash-based wallet proof

Two people who distrust each other sometimes want to spend in one transaction. They may be swapping assets, or making a *payjoin*, in which the payee adds an input of their own. With curves they can prove their parts separately and merge them without interaction, because Pedersen commitments to amounts add. [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) build Zswap on this.

Hashes do not add. In [the registry design](../systems/registry-specification.md), one of our hash-based versions of Zcash's proposed [Tachyon](../../01-tachyon.md) protocol, the amounts are summed inside a *wallet proof*, whose prover knows all of them. Two owners can make a proof each and link the two, but the link shows on chain. Can they instead make one proof together, just like that of a solo spend, without showing each other their witnesses?

They can, with no oblivious transfer and no multiplication triples. The proof grows by about 1 kB in 90. The price is interaction: 47 round trips and a 6.6 MB upload, for a payment with two inputs.

## The idea

A hash-based prover writes its witness as a table and encodes each row with a Reed–Solomon code. It hashes each column and builds a Merkle tree over the digests. It then answers a series of challenges, and opens a few of the columns. To hide the witness it mixes random values, the *masks*, into the rows and the answers, so that a few opened columns look uniform.

**The hashing can be passed along.** Suppose that the table has four rows, two belonging to an owner A and two to an owner B, so that a column reads $(b_1,b_2,a_1,a_2)$. Long inputs are hashed as a chain anyway, so let the column's digest be

```math
\mathsf{h}\big(\mathsf{h}(b_1,b_2),a_1,a_2\big).
```

B hashes its *segment* $(b_1,b_2)$ of every column and sends these inner digests to A. Then A finishes each chain, builds the tree and derives the Fiat–Shamir challenges. We call A the *finisher*, and B the *early* owner. B hands over its segments only for the columns that are opened. These go into the proof anyway, and the masks already make them safe to publish.

**The messages add.** The prover's answers are sums over constraints or over table entries. We write the circuit in two halves, and arrange the protocol so that it never multiplies a secret of A's by a secret of B's. Each sum then splits into two *shares*, and each owner can compute and mask its own. B sends its share, and A adds the two. The last stage of the proof works on a vector that is already masked, so A can run it alone.

**Only equalities cross.** The halves must still agree on a few values. For example, the amount that A's half hands over must be the amount that B's half takes in. We call such a value a *port*, and it stays off chain. Each half keeps a copy, and a constraint says that the copies are equal. That constraint is linear, so it too splits into shares.

The ports also explain what the shares reveal. Checked on their own, B's shares would fail the verifier's equation, since B's copies of the ports have nothing to cancel against. They miss by one field element, the *defect*, which is a linear function of B's ports and of public values. The distribution of the shares depends on B's witness through the defect and nothing else, whatever challenges A invents.

## What we prove

The theorems treat any number of *holders*, each with a part of the witness, under a short list of conditions on how the proof splits (Section A.2). Section C splits [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) between two owners in a way that meets them. The figures below are for that split, on the six parameter sets, or *shapes*, of Section E.

**The proof is sound even if every holder is corrupt** (Theorem 1). Here we model BLAKE3's compression function as a random oracle, even under keys that the attacker chooses, an assumption discussed in [the page on hash modes](../systems/hash-modes.md). The bound is the same formula as for the unsplit proof, and reaches 1 near $2^{128}$ classical or $2^{64}$ quantum queries. It covers wallet proofs. Merging them recursively assumes extraction, whether they are split or not.

**A finished proof does not show how many made it** (Theorem 2). If the holders are honest and use *true randomness*, meaning uniform bits, the proof's distribution depends only on its statement, up to a distance of $2^{-117}\sqrt{N}$ over $N$ proofs. This holds for any hash function and against unbounded attackers, so it covers quantum ones. *Seeded randomness*, expanded from a short secret as in our prototype, makes the privacy bounds computational (Theorem 5).

**Proving shows a partner only the ports and the statement** (Theorems 2 to 4). The finisher's witness is hidden with the same bound as above. Unlike the finisher, the early owner does not salt its digests, and we prove its privacy only with a random oracle. Salting would give it the finisher's guarantee, at the price of up to 3.4 kB and 54 more hashes for the verifier.

A ledger's ports include hashes that bind the witness, so it is not enough that two witnesses with the same ports look alike. We get a simulator by the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the circuit also accepts a hash preimage of zero, the *simulation trapdoor*. The simulator is given such a preimage as advice, so it is non-uniform. Nobody generates a secret, since zero is a public constant. We assume that a preimage exists and that nobody finds one, since whoever did could forge proofs.

## What it costs

The table is for two inputs and two outputs, with [counts](../../code/wallets/segmented-hash-proof/counts.out) and times from Section E. A *hash call*, or just *call*, is one BLAKE3 compression. The verifier's calls matter because a merge repeats them in a circuit.

| | Unsplit proof | Split proof |
| --- | --- | --- |
| Calls in the circuit | 1,781 | 1,793 |
| Calls by the verifier | 1,516 | 1,517 |
| Proof size | 88.7 kB | 89.9 kB |
| Proving with seeded randomness, in [our prototype](../../code/wallets/segmented-hash-proof/times.out) | 0.24 s | 0.26 s for both roles |
| Merging 16 proofs into one, per proof | 111 ms | 111 ms |
| Interaction while proving | none | 47 round trips; 6.6 MB from B to A |

A joint proof looks like a solo proof in the split format. So where joint spends are to stay hidden, solo spends must use that format too, and all rows but the last apply to every payment. The differences are small partly by luck. The split needs a signature check in each half, and the unsplit circuit already has two. With a single check and no certificates for delegates, it would need only 1,139 calls. And the unsplit column happens to leave its last hash call nearly empty (Section C.6).

Almost all of the upload is B's digests, one for each of 200,704 columns. We estimate about 4 s of network time, at 20 ms per round trip and 20 Mbit/s. With eight inputs the upload grows to 38 MB. B could instead build a salted Merkle tree of its own. [Ozdemir and Boneh](https://eprint.iacr.org/2021/1530) describe one tree per prover as an option for hash-based collaborative proofs. At two inputs, [we compute](../../code/wallets/segmented-hash-proof/counts.py) that this would cut the upload to 0.23 MB, but add 420 verifier calls and 27 kB to every proof.

## Where it stops

The early owner must never reuse its masks. A lost, restored or copied disk does the proof no harm, since each session draws fresh random bytes. But if a live session is rolled back, or the random generator fails, our protocol lets a malicious finisher collect answers to many challenges under the same masks, and solve for the early owner's witness (Proposition 8). The owner loses privacy, though not funds. If the finisher's masks repeat, a malicious partner can test guesses of its witness, and whether it can learn more is open (Section B.4). So the construction misses our goal that [a wallet keep no memory that matters](../../goals.md#r39). [Joint payments from linked proofs](session-memory-joint-payments.md) take another route, which survives replay and needs only three or four flows of messages.

The ports themselves say a good deal, including the asset and the amounts that cross. A partner needs no funds to see them, and a finisher that aborts may recognize the early owner's later spend. Only the finisher can raise the fee, and it can withhold the finished transaction. If the *anchor*, the ledger state that the proof refers to, expires, both owners must come online to prove again.

Last, the theorems are about the proof system. Section D adapts the ledger's rules to two owners, each with a single signing key. That the registry design's theorems carry over is a conjecture. The privacy of the ledger is open, including whether the rest of a transaction hides the number of owners.

## A. Definitions

The fields have characteristic 2, so all signs are plus signs. Upright A and B name holders, and bracketed letters such as (A) name conditions. $\mathrm{KL}$ is relative entropy in nats, and an advantage is a difference of probabilities of outputting 1.

### A.1 Fields, code and hash

**Fields.** A witness is made of 64-bit *words*, the elements of $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$. Bit $`\omega_{(i)}`$ of a word $\omega$ is its coefficient of $X^i$. Challenges come from the larger field $F=K[y]/(y^3+y+1)$, which has $q=2^{192}$ elements and is read as $K^3$. Put $\mathrm{eq}(r,z)=\prod_i(1+r_i+z_i)$, where an integer argument stands for its binary digits. A tilde is a multilinear extension, and $\langle\cdot,\cdot\rangle$ is the inner product.

**Code.** The code is Reed–Solomon, in a polynomial basis suited to binary fields. Let $s_0(Y)=Y$ and $`s_{i+1}=s_i^2+s_i`$. If $p$ has binary digits $p_i$, then $\chi_p=\prod_is_i^{p_i}$ is monic of degree $p$, and $\chi_0=1$. The evaluation points $\omega_0,\omega_1,\ldots\in K$ are distinct and in Cantor order, so that $`\mathcal{D}=\{\omega_0,\ldots,\omega_{63}\}`$ is the root set of $s_6$. A vector $f$ stands for the polynomial $\hat{f}=\sum_pf[p]\chi_p$, and its encoding is $\mathrm{Enc}(f)[x]=\hat{f}(\omega_x)$. Evaluating $\hat{f}$ at $Z$ is an inner product with the vector $\mathrm{ten}(Z)$, where $\mathrm{ten}(Z)[p]=\chi_p(Z)$.

**Hash.** For each *tweak* $\mathsf{t}$, a label that says where the hash is used, $`\mathsf{h}_{\mathsf{t}}`$ maps a 4-word key and 8 message words to a 4-word *digest*. One evaluation is a call, and in the prototype it is one keyed BLAKE3 compression. The 12 input words form three *slots* of 4 words each. A longer string is hashed by a *chain*, under the tweaks $(\mathrm{tag},x,\text{step})$. The first call takes the first 12 words. Each later call takes the previous digest as its key, and the next 8 words, with zero padding at the end.

### A.2 Split proofs

We start from an *interactive oracle proof* (IOP), in which some of the prover's messages are long strings, or *oracles*, that the verifier reads in only a few places. Section B needs just its outline.

**The IOP.** The prover sends one *secret oracle* $u:[n]\to K^w$, whose symbols $u[x]$ are the *columns*, and gets a challenge $c_0$. For $i=1,\ldots,r$ it sends a vector $m_i$ over $F$ and gets $c_i$. It then holds a vector $f$ over $F$. The rest of the IOP is the *tail*. There the verifier draws $t$ positions $\mathcal{X}$ and reads $u$ at them, once. Every other message or oracle of the tail is a fixed function of the statement $\mathsf{x}$, the transcript and $f$. So whoever is given $f$ and those columns can run the tail without the witness.

We ask that a prover with no witness must be lucky at some single challenge.

- **(K)** The IOP has *round-by-round knowledge errors* at most $\varepsilon$. That is, each prefix $\mathrm{tr}$ that ends with a prover move (full oracles included) has a set $\mathrm{Bad}(\mathrm{tr})$ of challenges of density at most $\varepsilon$, and a deterministic extractor maps every accepted transcript with no bad challenge to a witness.

**Splitting the relation.** There are $k$ holders. Holder $j$ has a witness $W_j$, a local relation that it must satisfy, and an *open value* $`\mathrm{open}_j(W_j)`$, which is what the other holders may learn of it. In the two-owner split this is the ports and the public words. A tuple $(W_1,\ldots,W_k)$ is a witness for $\mathsf{x}$ if every $W_j$ is locally valid and the open values are *linked* with $\mathsf{x}$, which is a public predicate. The value $`\mathrm{open}_k`$ determines $\mathsf{x}$.

**Splitting the prover.** From $W_j$ and uniform randomness, holder $j$ computes a *segment* $`\mathrm{seg}_j:[n]\to K^{w_j}`$. Fed a vector of challenges $c=(c_0,\ldots,c_r,\mathcal{X})$, it outputs in order the shares $m_1^j,\ldots,m_r^j$, then $f^j$, then $`\mathrm{seg}_j[x]`$ for $x\in\mathcal{X}$. Each output depends on $W_j$, the randomness and the earlier entries of $c$. One coordinate of $m_r$ is distinguished, and $e^j$ is its share.

Some challenges would be unsafe to answer. So before each output the holder applies a test, which reads only the entries of $c$ received so far. If the test fails, it outputs "stop" and ends. The vector $c$ is *good* for $j$ if $j$ does not stop.

The conditions on a split are these.

- **(A)** *The shares add.* There are public $K$-linear maps $\iota_j$ such that $`u[x]=\sum_j\iota_j(\mathrm{seg}_j[x])`$, $m_i=\sum_jm_i^j$ and $f=\sum_jf^j$ are the honest prover's values.
- **(M)** *All outputs but one are masked.* For good $c$ there is a tuple $y^j$ of *free values* such that all outputs other than $e^j$ are functions of $(c,y^j)$. For every locally valid $W_j$, this tuple is uniform on a set that depends on $c$ only. For any other $c$, either the entries read by the outputs sent extend to a good vector, or the outputs sent are uniform on a set that depends on $c$ only.
- **(L)** *The remaining output leaks only the defect.* For good $c$ and locally valid $W_j$, $`e^j=\Phi_j(c,y^j)+\delta_j(c,\mathrm{open}_j(W_j))`$ with public functions $\Phi_j,\delta_j$. The value $\delta_j\in F$ is the *defect*.
- **(S)** *The sum of the defects is public.* For linked open values, $\sum_j\delta_j$ is a function of $(\mathsf{x},c)$.
- **(U)** *Each column alone is uniform.* For every $x$ and $W_j$, $`\mathrm{seg}_j[x]`$ is uniform on $K^{w_j}$.
- **(Q)** *An unopened column stays unpredictable.* Let $`\mathrm{last}_j[x]`$ be a fixed set of $\ell/64$ words of $`\mathrm{seg}_j[x]`$ that enter the last call of $j$'s chain. For every locally valid $W_j$, every $c$, every $i$ and every $x$ not opened by the first $i$ outputs, $`\mathrm{last}_j[x]`$ is uniform given those outputs.

### A.3 Format and protocol

Holders $1,\ldots,k-1$ are *early*, and holder $k$ is the *finisher*. Each hashes under a tag of its own.

A finite *list of circuits* is fixed in advance. Each item names a shape, the circuits of all holders and a 4-word *circuit key*, and the keys are distinct. Every holder takes the shape and all circuits from its own copy of the list, never from a partner, since a malicious circuit could read its masks. It refuses a locally invalid witness, and answers each step of a session once.

**Digests.** Holder 1 sends $`\mathrm{dig}_{1,x}`$, the chain of $`\mathrm{seg}_1[x]`$, for all $`x<n`$. An early holder $j>1$ sends $`\mathrm{dig}_{j,x}`$, the chain of $`\mathrm{dig}_{j-1,x}\Vert\mathrm{seg}_j[x]`$.

**Salting.** A *salted* holder mixes a salt into both its segment and the digest that it received. After receiving all the digests, it draws $\tau\in K^{w_j+11}$, $\varsigma\in K^4$ and, for each column, $`\mathrm{salt}_x\in K^8`$. Let the matrix $`T[i,i']=\tau_{i+i'}`$ have $w_j+4$ rows and 8 columns, with $T''$ the first $w_j$ rows and $T'$ the last four. In place of the string above, the holder chains

```math
(\mathrm{dig}_{j-1,x}+\varsigma+T'\mathrm{salt}_x)\ \Vert\ \mathrm{salt}_x\ \Vert\ (\mathrm{seg}_j[x]+T''\mathrm{salt}_x).
```

For $j=1$ the first four words, $T'$ and $\varsigma$ are absent. The finisher is always salted. The format fixes which early holders are, and they send $(\tau,\varsigma)$ with their digests and the salts with their openings.

**Trees.** The finisher's digests $d_x$ are the leaves of the BLAKE3 wallet proof's commitment. The positions are cut into $t$ consecutive runs, the *strata*, and the verifier will open one position in each. Each stratum has a tree, and a chain over their roots gives the root of the commitment. The tail's oracles are committed in the same way, with unsalted chains as leaves.

**Transcript.** The transcript is a chain of calls with the step in the tweak. Round 0 absorbs the circuit key and $\mathsf{x}$, then the root and all $(\tau,\varsigma)$, with the finisher's $\varsigma$ inside the round's last call. Each later round absorbs its message. A challenge is cut from *squeeze blocks*, the digests of the round's last input under successive counters in the tweak. Each squeeze block costs a call, and block 0 is the next key.

**Tweaks.** A tweak encodes the kind of call, the shape, the holder, the level (which oracle is being committed), the step and the index, injectively. So a slot that holds a digest unchanged has just one *child tweak*, that of the call which made the digest. Different slots of a call have different child tweaks, and the child relation is acyclic.

**Rounds.** In each round the early holders send their shares. The finisher adds its own, absorbs the sum and returns only the challenge. It then collects the $f^j$ and runs the tail. The tail includes *grinding*, a small proof of work before positions are drawn, for which the finisher takes the least nonce that works. It sends $\mathcal{X}$ as soon as it is drawn, and collects the opened segments. It verifies the proof, and *releases* it, or hands it out, if it is accepted.

A *solo* prover runs all the roles, with independent randomness.

**Verifying.** At each $x\in\mathcal{X}$ the verifier recomputes the chains in order, forming the first four words of each later chain from the digest that it has just computed. It reads $u[x]$ from the segments by (A).

### A.4 Games

In the privacy games both witnesses of a request use one item of the list of circuits. An adversary may be quantum, but its messages to and from honest holders are classical.

**Knowledge soundness.** An adversary plays all the holders, makes $q_A$ oracle queries and outputs triples (circuit, statement, proof). It wins if the verifier accepts a triple for which the extractor returns no witness. Classically, the extractor reads the log of queries. In the quantum game it uses [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, which keeps a superposition of such logs, and measures that database once at the end.

**Hiding for holder $j$.** The adversary starts up to $N$ sessions, each with two locally valid witnesses $W^0,W^1$ of equal open value. The session runs holder $j$ on $W^{\mathsf{b}}$, for a hidden bit $\mathsf{b}$. The adversary plays all the other holders. It sends arbitrary digests, shares and (if $j$ is early) challenges, interleaves and aborts sessions at will, and sees all that $j$ sends.

This is weaker than the $t$-zero knowledge of [Ozdemir and Boneh](https://eprint.iacr.org/2021/1530), where corrupt provers learn only whether the joint witness is valid. We concede the open value, even to an adversary with no valid witness.

**Outsider game.** The adversary submits up to $N$ statements, each with two witness tuples. It gets the proof that honest holders make from tuple $\mathsf{b}$, or $\bot$ if none is released. The two tuples may have different ports, and may belong to one owner or to several.

**Simulation for holder $j$.** This is like hiding, but with one witness $W$ per session. The adversary must tell holder $j$ from a simulator that gets only $`\mathrm{open}_j(W)`$.

**Restore.** With seeded randomness (Theorem 5), the only state kept between sessions is a seed. So losing, rolling back or copying a disk only starts further sessions under that seed. A session's state stays in memory, and a session cannot be resumed. A copy of a live session's memory, such as a snapshot or a hibernation or swap file, is a *fork*. The games exclude forks, and Section B.4 and Proposition 8 show what one can cost.

## B. Results for any split

Privacy rests on four lemmas. The conditions of Section A.2 speak of challenges fixed in advance, while a malicious finisher chooses each one after seeing the earlier shares. The first lemma says that this makes no difference: if two responders' outputs have exactly the same distribution on every fixed list of inputs, they also do against an adaptive questioner.

**Lemma 1 (adaptive challenges).** Let two responders compute output $i$ from their randomness and the first $i$ inputs. For a view $v$ (inputs and outputs) let $p(v),p'(v)$ be the probabilities that they give the outputs of $v$ when fed the inputs of $v$. Let a strategy choose each input from earlier outputs and from randomness $\varrho_S$ that is independent of the responder's.

- (a) Given $\varrho_S$, the run produces a prefix $v$ exactly when $v$ is consistent with the strategy and the responder, fed the inputs of $v$, gives its outputs.
- (b) If $p=p'$ on a set $\mathcal{V}$ of full views, then the joint distribution of $\varrho_S$ and ($v$ if $v\in\mathcal{V}$, else $\bot$) is the same for both responders.

*Proof.* (a) Induct on the length. If the shorter prefix was produced, the next input is the strategy's, and the next output is the one given on the inputs of $v$. (b) Extend the strategy so that it asks to the end. By (a), a view $v$ has probability $p(v)$ if it is consistent and 0 otherwise, and $\bot$ has the remaining mass. $\square$

A party that exchanges finitely many classical messages acts as a mixture of deterministic strategies, so Lemma 1 covers unbounded and quantum parties. It follows that a holder's shares and openings reveal only its defect.

**Lemma 2 (one element).** Assume (M) and (L). Against any strategy whose randomness is independent of holder $j$'s, the joint distribution of that randomness and the view (inputs, outputs and stops) depends on a locally valid $W_j$ only through the function $`\delta_j(\cdot,\mathrm{open}_j(W_j))`$. Nothing is assumed about the other holders' witnesses.

*Proof.* Fix $c$. If it is good, the outputs are a function of $c$, the uniform tuple $y^j$ and the defect. Otherwise the point of the stop is fixed by $c$, and the outputs sent are either a marginal of a good case or uniform on a fixed set. Apply Lemma 1(b) with all views. An abort by the strategy leaves a prefix. $\square$

To establish (M), Section C.5 lines up the outputs so that each has a mask which no earlier one has used.

**Lemma 3 (triangular masks).** Cut independent uniform masks, and the outputs, into ordered blocks. Suppose that output block $i$ reads only mask blocks up to $i$, and that for each fixing of the earlier ones it is a surjective additive function of mask block $i$, plus a constant. Then the outputs are jointly uniform.

*Proof.* The fibers of a surjective homomorphism have equal size. So output block $i$ is uniform given the earlier mask blocks, and hence given the earlier outputs. $\square$

That leaves the digests. We want them to hide for any hash function, and appending a salt is not enough, since the function might ignore it. This is why a salted holder also adds a linear image of the salt to the data. The hash's input is then a uniform point in a coset of a random subspace, and the data only choose the coset. The coset has $2^{512}$ points and a digest only $2^{256}$ values. On average over the subspace and the coset, the digest is almost that of a uniform point in the whole space.

**Lemma 4 (coset leaf).** Let $`g:K^a\times K^8\to\{0,1\}^{256}`$ be any function, $P$ the distribution of $g$ on a uniform input, and $`P_{T,v}`$ the distribution of $g(v+Ts,s)$ for uniform $s\in K^8$. If $`T[i,i']=\tau_{i+i'}`$ with uniform $\tau$, and $v$ is uniform and independent of $\tau$, then $`\mathbb{E}\,\mathrm{KL}(P_{T,v}\Vert P)\le 2^{-256}`$.

*Proof.* The characters of $K^a$ are $v\mapsto\psi(\langle\alpha,v\rangle)$, for a fixed nontrivial character $\psi$ of $K$. We have $\langle\alpha,Ts\rangle=\langle\alpha T,s\rangle$ with $`(\alpha T)_{i'}=\sum_i\alpha_i\tau_{i+i'}`$. For $\alpha\ne 0$, let $`i^{*}`$ be the last index with $`\alpha_{i^{*}}\ne 0`$. Then $\alpha T$ is triangular in $`\tau_{i^{*}},\ldots,\tau_{i^{*}+7}`$, so it is uniform on $K^8$.

Fix $z$ with $P(z)>0$, and let $\hat{g}(\alpha,\alpha')$ be the Fourier coefficients of the indicator of $g^{-1}(z)$, so that $\hat{g}(0,0)=P(z)=\sum\hat{g}^2$. Averaging over $s$ gives $`P_{T,v}(z)=\sum_{\alpha}\hat{g}(\alpha,\alpha T)\psi(\langle\alpha,v\rangle)`$. By Parseval's identity,

```math
\mathbb{E}_v\big(P_{T,v}(z)-P(z)\big)^2=\sum_{\alpha\ne 0}\hat{g}(\alpha,\alpha T)^2,
```

whose mean over $\tau$ is at most $2^{-512}P(z)$. Divide by $P(z)$ and sum over at most $2^{256}$ values $z$. This bounds the chi-squared divergence, which bounds $\mathrm{KL}$ because $\ln y\le y-1$. $\square$

### B.1 Knowledge soundness

The extractor works as usual. It follows digests backward through the query log, from the transcript to the root, down the trees and along the chains, until it has the columns. Who made each call is irrelevant, which is why all the holders may be corrupt.

There is one new obstacle. A salted chain starts from a masked copy of the previous holder's digest, so the trail seems to end there. But the mask is determined by the salt, which is in the chain, and by $(\tau,\varsigma)$, which the transcript absorbs before the first challenge. The extractor can unmask the digest at that point, and that is soon enough. The following definitions allow for such late steps.

Bundle the squeeze blocks of one input $I$ into one oracle answer $H(I)$, whose digest is block 0. $H$ is a random oracle on the tweaks of chains, trees, roots and transcripts, and the relation does not depend on it. A *database* $\Delta$ is a finite partial function from inputs to answers. $\mathrm{Col}$ is the set of databases that have two entries of equal tweak and digest.

A *reading rule* is a strict partial order $\prec$ on tweaks, with a deterministic procedure. For $\Delta\notin\mathrm{Col}$, an input $I$ issues a sequence of *pointers* $(\mathsf{t}',d)$ with $\mathsf{t}'\prec\mathsf{t}(I)$, at most one per tweak. A pointer resolves to the entry with that tweak and digest, together with that entry's own reading, or to nothing. Each pointer may depend on $I$ and on earlier resolutions. The *reading* $`\mathrm{read}_{\Delta}(I)`$ is $I$ with all its resolutions.

Given sets of answers $\mathrm{Bad}(\text{reading})$ of density at most $\varepsilon$, let $\mathsf{P}$ be $\mathrm{Col}$ together with the databases that have an entry $`\Delta(I)\in\mathrm{Bad}(\mathrm{read}_{\Delta}(I))`$. These are the databases in which the prover has been lucky.

**Lemma 5 (database bound).** Adding a uniform entry at a new input $I$ moves $\Delta$ into $\mathsf{P}$ with probability at most $\varepsilon+|\Delta|/2^{256}$, and out of $\mathsf{P}$ with probability at most $|\Delta|/2^{256}$. After $Q$ queries, $\Pr[\Delta\in\mathsf{P}]$ is at most $Q\varepsilon+Q^2/2^{257}$ classically, and at most $10Q^2(\varepsilon+Q/2^{256})$ for the measured compressed oracle.

*Proof.* Adding an entry never removes a collision, so let $\Delta\notin\mathrm{Col}$. Let $Z$ hold the digests of entries with tweak $\mathsf{t}(I)$, and the values of pointers to $\mathsf{t}(I)$ issued by entries of $\Delta$. An entry gives at most one element of $Z$, since issuers have larger tweaks. If the new digest is outside $Z$, there is no collision, and by induction along $\prec$ and along each pointer sequence no old reading changes. The reading of $I$ uses smaller tweaks only, so the new answer is bad with probability at most $\varepsilon$.

The classical bound sums this over $`|\Delta|<Q`$. The quantum bound follows from the two probabilities by equations (3) and (4) and Theorem 2.4 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). Lemma 8 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) spells out that step. $\square$

**Theorem 1 (knowledge soundness).** Assume (K), let $H$ be a random oracle, and let the verifier make $k_V$ calls in all. Against classical queries the knowledge soundness error is at most

```math
Q\varepsilon+Q^2/2^{257},\qquad Q=q_A+k_V.
```

Against quantum queries it is at most

```math
10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256},\qquad Q=q_A+2k_V.
```

*Proof.* Order the tweaks of a shape: chains by holder and step, then trees by height, then roots, and the transcript by step. Every slot that holds a digest unchanged points to its child tweak. The first call of a salted chain issues no pointer. The last transcript call of round 0 does so in its place: after resolving its other pointers, it knows the root, all $(\tau,\varsigma)$ and the finisher's chains. For each $x$, and in descending order for each salted holder $j>1$ whose chain at $x$ is complete, it takes the key of that chain's first call, and points to the last tweak of holder $j-1$ at $x$ with the value $`\text{key}+\varsigma+T'\mathrm{salt}_x`$. This is one pointer per tweak, so it is a reading rule.

Parse the reading of a round's last call as a prefix of the IOP. Where all the chains at $x$ are complete, get $u[x]$ from their words by removing the salts and applying (A). Elsewhere put $u[x]=0$. Later oracles are read likewise. Let $\mathrm{Bad}$ be the answers whose challenge is bad for that prefix. It is empty for other calls, incomplete transcripts and unlisted circuits.

Suppose that the final database is outside $\mathsf{P}$ and contains the verifier's calls, and take an accepted proof. With no collisions, each pointer along the verifier's chains resolves to the verifier's own call. For a salted key this holds because the verifier formed the key from the digest that it had just computed. So the prefixes extend one another to an accepted IOP transcript with no bad challenge, and (K) gives a witness.

Classically the database is the log, which contains the verifier's calls. In the quantum game, repeat those calls once. By Lemma 2.6 of Don, Fehr, Majenz and Schaffner, the measured database contains them except with probability $2k_V/2^{256}$. Now apply Lemma 5. $\square$

The extractor sorts the database, reads at most one entry for each tweak of a proof's shape and runs the extractor of (K). In the quantum game it also runs the compressed oracle, which with plain gates takes time $O(Q^2)$, up to a polynomial in the lengths. An assumption that counts time and is broken with an extracted witness, such as that nobody finds the preimage in Theorem 4(b), must hold at that cost, which Section E of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) sizes.

A merge computes the verifier's hashes in a circuit, and so leaves this model. Section F of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) describes what recursion assumes instead.

### B.2 Hiding

A holder shows two kinds of thing: its digests, and the outputs of Section A.2, for which it acts as a responder in the sense of Lemma 1. So each hiding proof has two moves. It replaces the digests by values that do not depend on the witness, and then shows that the outputs are alike for the two witnesses. For a salted holder, Lemma 4 makes the first move at a cost of $2^{-256}$ per column in relative entropy, or $\kappa=n/2^{256}$ per session.

**Theorem 2 (any hash).** Fix any functions $`\mathsf{h}_{\mathsf{t}}`$, and let the holders use true randomness.

- (a) Under (M), (L) and (U) for a salted holder $j$, the hiding advantage is at most $\sqrt{2N\kappa}$. This holds even if the adversary also gets $(\tau,\varsigma)$, all of $j$'s digests and shares, $f^j$, and its opened segments and salts, in failed runs too.
- (b) Under (A), (S), (M) and (L) for all holders and (U) for the finisher, the outsider advantage is at most $\sqrt{2N\kappa}$.

*Proof.* (a) In one session, let $g_x$ be the chain at $x$ as a function of the salted string. Put $`v_x=(\mathrm{seg}_j[x],\mathrm{dig}_{j-1,x}+\varsigma)`$, and let $P_x$ and $`P_{x,T,v}`$ be the distributions of Lemma 4. Drawing $`\mathrm{salt}_x`$ and hashing is the same as drawing $`d_x\sim P_{x,T,v_x}`$, and then the salt uniformly among those that give $d_x$. The *ideal* session draws $d_x\sim P_x$ instead (and any salt if none fits).

The history fixes $W$ and the received digests. Given the history, both sessions draw a tuple of $\tau$, $\varsigma$, the responder's randomness, digests and salts, and the ratio of their probabilities is $`\prod_xP_{x,T,v_x}(d_x)/P_x(d_x)`$. Holder $j$ sends nothing before it has received the digests, so those are independent of $(\tau,\varsigma)$ and of its randomness. By (U), each $v_x$ is then uniform and independent of $\tau$, and Lemma 4 bounds the conditional $\mathrm{KL}$ by $\kappa$. All other moves have the same conditional distribution in both games, so the chain rule gives $\mathrm{KL}\le N\kappa$. Pinsker's inequality gives distance $\sqrt{N\kappa/2}$ for each $\mathsf{b}$.

In the ideal game, switch the sessions from $W^0$ to $W^1$ one at a time. For one session, $(\tau,\varsigma,d)$ is independent of the responder's randomness. An opened salt is a function of these, the received digest, the opened segment and further independent randomness. If $j$ is the finisher, its challenges, tail, release decision and proof are functions of $\mathsf{x}$, $(\tau,\varsigma,d)$, its outputs, the opened salts and the adversary's messages, and $\mathsf{x}$ is fixed by $`\mathrm{open}_k`$. So everything outside the responder is a strategy with independent randomness, and fixing that randomness fixes $(W^0,W^1)$. By Lemma 2, the view does not change.

(b) Use the same ideal game for the finisher, with the early holders' randomness in the history. There $(\tau,\varsigma,d)$ is independent of the randomness behind every holder's outputs. Take all the holders together as one responder, whose outputs are the summed messages, $f$ and all opened segments. Treat the $(\tau,\varsigma)$ and salts of salted early holders as randomness of the strategy. The digests at opened positions, and hence the finisher's opened salts, are functions of the view and of independent randomness.

If $c$ is good for all holders, $y^1,\ldots,y^k$ are independent and uniform, and $\sum_je^j=\sum_j\Phi_j(c,y^j)+\sum_j\delta_j$ is a function of $(\mathsf{x},c,y)$ by (S). So on such views $p$ depends on the witnesses only through $\mathsf{x}$, and the other views give $\bot$. Apply Lemma 1(b). $\square$

Part (b) is the sense in which a joint proof looks like a solo one. It compares proofs of one statement. Whether the statement itself hides the number of owners is a question about the ledger (Section D).

Part (b) asks nothing of the early holders' digests, because the finisher's salt covers them. So an early holder may skip salting, at a risk only from those who see its messages. Against them it relies on the hash.

**Theorem 3 (unsalted early holder).** Let $\mathsf{h}$ be a random oracle on the tweaks of the last call of $j$'s chains, and elsewhere any function independent of it. Assume (M), (L) and (Q) and true randomness, and let the other parties make $Q$ queries to those tweaks. Then the hiding advantage is at most $(2Q+nN)N/2^{\ell}$ for classical queries, and at most $4(Q+\sqrt{Q})\sqrt{N/2^{\ell}}+nN^2/2^{\ell}$ for quantum ones.

*Proof.* Take classical queries first. Change the game so that a session draws all $n$ digests uniformly, and writes an entry (last input, digest) into the lazily sampled table only when it opens $x$. The games agree until one of two things happens: a query, made at any time, equals the last input at $x$ of a session that has not yet opened $x$; or two sessions have the same last input at some $x$.

We bound these in the changed game. There a session's randomness influences the run only through its outputs, since a written input is a function of the received digest and the opened segment. Fix all other randomness. By Lemma 1(a), conditioning on the run up to a query is conditioning on a prefix of outputs at fixed challenges, so $`\mathrm{last}_j[x]`$ is uniform by (Q). For a session that starts later, use the empty prefix. A query names one $x$ by its tweak, so the queries cost $QN/2^{\ell}$. Of two sessions, the later one's words are uniform and independent of the earlier one's, so repeats cost $nN^2/2^{\ell+1}$.

In the changed game, Lemma 2 switches the sessions one at a time. Add the bounds for $\mathsf{b}=0,1$.

For quantum queries, apply Lemma K3 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md), with its halting rule S2 and the changed game as the ideal run. A session draws its randomness when it starts to hash, closes its $n$ last inputs at that step, takes its digests from closed calls, and releases the input at $x$ when it opens $x$. A point names one $x$, so by (Q) with the empty prefix each Close is coined with bound $2^{-\ell}$. In the changed game, the toolkit's view fixes a session's randomness only through a prefix of outputs at fixed challenges. So given that view, a point is closed and unreleased with probability at most $N/2^{\ell}$. With $Q$ in place of the depth, as S5 allows, the lemma charges $2Q\sqrt{N/2^{\ell}}+2\sqrt{QN/2^{\ell}}$ in each world. The only bad step is a repeat, at the same cost as before. Everything outside one session's responder, the oracle included, is a quantum party that exchanges classical messages with it, so Lemma 2 still applies. $\square$

The two-owner split has $\ell=320$ (Theorem 7). Only the proof's intermediate game writes into the oracle's table, so the simulator of the next section will not have to program it. But the theorem does idealize calls that a merge evaluates in a circuit.

An eavesdropper on the holders' link sees nothing that the holder at either end does not. By Theorems 2(a) and 3, applied to one holder at a time, it learns at most the open values. Those include ports that outsiders must not see, so the link is encrypted.

### B.3 Simulation

Hiding compares two witnesses with the same open value. It says nothing when $`\mathrm{open}_j`$ binds $W_j$, as a ledger's ports do. The trapdoor repairs this by giving every open value a second witness, which nobody can find.

**Trapdoor form.** Let $`H_{\mathrm{td}}`$ be a concrete hash of 64 bytes, under a tweak that the proof system does not use. Holder $j$'s witness now has four parts: an *inner* witness for the original local relation, whose open words are $o^{\mathrm{in}}$; *outer* words $o$; a bit $`\mathrm{td}_j`$; and a string $`s^{*}`$. They satisfy

```math
(1+\mathrm{td}_j)(o+o^{\mathrm{in}})=0,\qquad\mathrm{td}_j\,H_{\mathrm{td}}(s^{*})=0,
```

and $`\mathrm{open}_j=o`$. An honest holder sets $`\mathrm{td}_j=0`$, which forces the outer words to equal the inner ones. With a preimage of zero, a holder could set $`\mathrm{td}_j=1`$ and choose the outer words freely. Open words that are circuit constants need no such constraint. The cost is one call per holder.

Part (a) of the next theorem says why we need such help. A simulator with no special powers would be a way to find witnesses.

**Theorem 4 (simulation).**

- (a) Assume (K). Let a simulator get $`\mathrm{open}_j`$, query $H$ without programming it, and interact with honest other holders so that a proof is accepted with probability $p$. Then running them all with the extractor, given $`\mathrm{open}_j`$ and the others' witnesses, yields a full witness for $\mathsf{x}$ with probability at least $p$ minus the bound of Theorem 1.
- (b) In the trapdoor form, an extracted witness consists of inner witnesses with linked inner words, or contains $`s^{*}`$ with $`H_{\mathrm{td}}(s^{*})=0`$.
- (c) Let such an $`s^{*}`$ exist. Take it as advice, and one fixed inner witness $W_j^{\dagger}$ for each item of the list of circuits. Running holder $j$ on $`(W_j^{\dagger},o,1,s^{*})`$ is a simulator, under the hypotheses and with the advantage bound of Theorem 2(a) or Theorem 3. Running all holders this way, on outer words linked with $\mathsf{x}$ that a public function computes from $\mathsf{x}$, simulates released proofs from $\mathsf{x}$, under the hypotheses and with the bound of Theorem 2(b).

*Proof.* (a) The simulator and the honest holders form an adversary for Theorem 1. (b) If all $`\mathrm{td}_j=0`$, the inner and outer words agree. (c) The real and the simulated witness are both locally valid with equal open value, or both tuples are witnesses for $\mathsf{x}$. $\square$

In the two-owner split such outer words are the public words that $\mathsf{x}$ fixes, and any one value of the ports in both halves.

So when witnesses are hard to find, a simulator like that of (a) needs programming or advice, and ours takes advice. That zero has a preimage is an assumption on $`H_{\mathrm{td}}`$, and a random function from 64 bytes to 32 misses zero with probability about $e^{-2^{256}}$. Part (b) is meaningful only for adversaries who lack that advice. With seeded randomness, (c) needs a PRF that is secure against non-uniform distinguishers.

### B.4 Seeded randomness, for two holders

A single prover can derive its masks from a seed and its witness, and then a repeated run only repeats the proof. That is not enough for an early holder, whose challenges come from someone else and can change while its witness stays the same. So each holder also mixes in fresh random bytes, and a value from its partner.

Call the finisher A and the early holder B. Let $\mathsf{F}$ be a PRF with multi-key advantage $`\mathrm{Adv}_{\mathrm{prf}}`$, against distinguishers that run the whole game, with the adversary's power and any advice that the simulator holds. They query $\mathsf{F}$ classically and have the adversary's access to $\mathsf{h}$, and $\mathsf{F}$ does not use the tweaks that Theorem 3 treats as an oracle. Let $\mathrm{key}$ be an injective name for the list of circuits, the circuits in use, the shape, the tags and the build of the software. The fresh bytes are 32-byte strings $`\mathrm{fr}_A`$ and $`\mathrm{fr}_B`$.

1. A first sends the 32-byte nonce $`n_A=\mathsf{F}(\mathrm{seed}_A;0,\mathrm{key},W_A,\mathrm{fr}_A)`$.
2. B's randomness is $`\mathsf{F}(\mathrm{seed}_B;1,\mathrm{key},W_B,\mathrm{fr}_B,n_A)`$.
3. A's randomness is $`\mathsf{F}(\mathrm{seed}_A;2,\mathrm{key},W_A,\mathrm{fr}_A,\mathrm{Hash}(\text{all digests of B}))`$.

The seeds key nothing else, and no other randomness is drawn.

**Theorem 5 (seeded randomness).**

- (a) If honest holders draw $\mathrm{fr}$ uniformly in each session, the bounds of Theorems 2, 3 and 4(c) grow by at most $`2\mathrm{Adv}_{\mathrm{prf}}`$, plus $N^2/2^{256}$ per honest role, for any number of restores and disk clones.
- (b) Let B be unsalted and satisfy (U), or be salted, in which case $w_B$ below stands for 8, the number of words in a salt. In the outsider game, let the adversary choose both strings $\mathrm{fr}$ and which honest seeds act, provided that two requests have equal inputs for $\mathsf{b}=0$ exactly when they do for $\mathsf{b}=1$. Then the bound of Theorem 2(b) grows by at most $`2\mathrm{Adv}_{\mathrm{prf}}+2\mathrm{Adv}_{\mathrm{cr}}+N^2/2^{256}+N^2/2^{64w_B}`$, where $`\mathrm{Adv}_{\mathrm{cr}}`$ bounds finding a collision in $\mathrm{Hash}$ or in B's chain.

*Proof.* Replace $\mathsf{F}$ by random functions in each world. (a) Two sessions of one role share $\mathrm{fr}$ with probability at most $N^2/2^{257}$ per world. Otherwise all inputs are new, so the randomness and the nonces are uniform and independent.

(b) A repeated request repeats its answer in both worlds. Compare with the game in which each new request gets fresh randomness for both roles. Different inputs of A give distinct nonces $n_A$, except with probability $N^2/2^{257}$, and then a new request gives a new input for B's randomness. So $`\mathrm{seg}_B[0]`$, or $`\mathrm{salt}_0`$ if B is salted, is uniform, and differs from all earlier ones except with total probability $N^2/2^{64w_B+1}$. A repeated hash of B's digests is then a collision. Otherwise A's input is new too, and the games agree. $\square$

Part (b) covers a solo wallet whose random generator has failed. It is the reason for putting $W_A$ inside $n_A$. Without it, a change in $W_A$ alone would repeat B's masks under new challenges. The two proofs would open up to $2t$ columns, which is 98 for a payment with two inputs, while Section C sets aside masks for only 64.

Part (b) also covers a forked solo prover, which either repeats its proof or differs in some $\mathrm{fr}$. Here seeded randomness is safer than true randomness. With true randomness, a fork after B's digests would draw new masks for A alone, and outsiders would see B's masks under two sets of challenges.

Against a malicious partner, both holders need their fresh bytes. Proposition 8 shows what B loses without them. For A, suppose that its generator has failed, so that $`\mathrm{fr}_A`$ repeats, and that it runs twice on one witness. If B sends the same digests both times, A reuses its masks. B completes the first run honestly, and in the second alters a share near the start to change a challenge. In the protocol of Section C, the masks then cancel from the difference between A's next messages in the two runs, and [our prototype's test](../../code/wallets/segmented-hash-proof/split/src/views.in) confirms that what remains depends on $W_A$. B reads the first run's message from the released proof, and gets a hash of the second run's as a challenge. So B can test a guess of A's whole witness. A fork of A would give B the same two runs. Whether B can learn more is open.

**A stolen seed.** The theorem needs the seeds to stay secret. Part (a) also holds against an adversary who reads them from a disk, if $\mathsf{F}$ is a PRF with $\mathrm{fr}$ as the key and the seed as an input, and $\mathrm{fr}$ is never stored. Each $\mathrm{fr}$ is then a fresh key, used at distinct inputs, so the same proof applies with the multi-key advantage under those keys. Part (b) fails, since whoever has the seeds and both strings $\mathrm{fr}$ can recompute the proof from a guess of the witnesses.

**The size of the PRF term.** Take $\mathsf{F}$ to be one random oracle, with $U$ secret keys of 32 bytes, to which the adversary makes $q_F$ queries. Then $`\mathrm{Adv}_{\mathrm{prf}}\le q_FU/2^{256}+U^2/2^{257}`$ for classical queries, and the first term becomes $4q_F^2/\lfloor 2^{256}/U\rfloor$ for quantum ones, by Corollary K3a and Lemma K5 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md). The prototype expands a 32-byte key for each session and role, so there $U$ grows with the number of sessions, however few the seeds. Section E gives the values.

## C. The two-owner split

We now split the hiding IOP of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), whose skeleton is that of Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329). Each owner has one *half* of the witness, indexed by $`h\in\{0,1\}`$. A is $h=0$ and finishes. B is $h=1$, early and unsalted.

Most of the IOP is linear in the witness, and splits by itself. The exception is the sumcheck over the product constraints. A sumcheck reduces a claim about a sum to a claim about one random point, a variable at a time, and here the owner $h$ is one more variable. As long as $h$ is left alone, each round's message is a sum of one term per half. This is the distributed sumcheck of deVirgo, by [Xie et al.](https://arxiv.org/abs/2210.00264) (Section 4.2), which [Li et al.](https://eprint.iacr.org/2024/1273) build on. Neither hides one prover's witness from the others. But suppose that only $h$ is left, so that A has a product $a_0b_0$ and B a product $a_1b_1$. A round on $h$ would send $(a_0+a_1)(b_0+b_1)$, which contains $a_0b_1$, and neither owner can compute that.

So we stop the sumcheck one round early, and check each half's last product separately. What remains is linear, and there the halves can be mixed freely.

### C.1 Shape and relation

**Shape.** The secret oracle is *level* 0, and the tail commits to ever shorter vectors at levels $1,\ldots,J$, with $J\ge 1$. Level $l$ has $t_l$ strata of $2^{d_l}$ positions, where stratum $i$ is $[i2^{d_l},(i+1)2^{d_l})$, and it uses $g_l$ bits of grinding. For $l\ge 1$ it shortens the vector by a factor of $2^{k_l}$. A shape fixes these parameters, a size $\nu$ and a final length $n_f$. They determine the rest:

| Quantity at level $l$ | Value |
| --- | --- |
| Number of variables | $m_0=\nu+3$ and $`m_l=m_{l-1}-k_l`$ |
| Message length | $N_l=n_f2^{m_l-m_J}$ |
| Degree of the code | $D_l=N_l-1$ |
| Length of the code | $n_l=t_l2^{d_l}$ |

A level-$`l`$ *message* is a vector of $2^{m_l}$ entries that vanishes at positions $p\ge N_l$. We require $\nu\le 11$, $t_0\le 63$, $k_1\ge 2$, $n_f\le 2^{m_J}$, $1\le D_l\le n_l-2$ and $N_0\ge 256$. The $n$ and $t$ of Section A are $n_0$ and $t_0$. For example, the smallest shape has $\nu=10$ and $J=1$. It encodes rows of $N_0=7{,}744$ words into $n=200{,}704$, and opens $t=49$ columns.

**Table.** Each half has $2^{\nu}$ *blocks* of 256 words, and a block has room for one hash call of the circuit. The blocks are laid side by side in a table with 25 nonzero rows. For $`\mathrm{low}<8`$, word $8\eta+\mathrm{low}$ of block $\beta$ is $W_h[\eta,p]$, in row $\eta$ at position $p=8\beta+\mathrm{low}$. It is zero for $\eta\ge 25$ or $p\ge N_0$. The positions $`p<256`$ are the *zone*, which holds masks in place of witness. Let $`z_{h,\beta}\in\mathbb{F}_2^{2^{14}}`$ be the bits of a block, set to zero in the zone.

**Local relation.** There are three kinds of constraint. Bit constraints, the same in every block, compute the hash. Two *lanes* hold products in $F$: single products in lane 1, and weighted sums of eight in lane 2. Linear constraints wire the blocks together. A circuit fixes the lanes' tables $`a_{l,h},b_{l,h},c_{l,h}`$ and the table $`\mathsf{L}_h`$ as $F$-linear maps of $W_h$ that read only words off the zone. With $\circ$ the entrywise product, $W_h$ is locally valid if:

- (bits) $`\mathsf{A}z_{h,\beta}\circ\mathsf{B}z_{h,\beta}=\mathsf{C}z_{h,\beta}`$ for all $\beta$, with fixed binary matrices $\mathsf{A},\mathsf{B},\mathsf{C}$;
- (lanes) $`\mathrm{err}_{1,h}=a_{1,h}\circ b_{1,h}+c_{1,h}=0`$ and $`\mathrm{err}_{2,h}(\xi')=\sum_{i<8}\mathrm{eq}(r_{3..5},i)(a_{2,h}b_{2,h}+c_{2,h})(i,\xi')=0`$ in $F^{2^{\nu+2}}$, with the constants $r_i$ of step 0 below;
- (linear) $`\mathsf{L}_h=0`$ in $F^{2^{\nu+2}}$.

**Linking.** The open value $`\mathrm{open}_h(W_h)`$ consists of eight fixed *public words* $W_h^{\mathrm{pub}}$ off the zone, and a *port table* $`\mathsf{P}_h\in F^{2^{\nu+2}}`$, which is another such linear map of $W_h$. The statement is $`\mathsf{x}=(1,\mathsf{x}_1,\ldots,\mathsf{x}_7)`$. Words 1 to 4 are the *statement digest*, a hash of the payment's public data, and words 5 to 7 are constants. Only A's half carries the digest: put $\mathsf{x}^0=\mathsf{x}$, and let $\mathsf{x}^1$ be $\mathsf{x}$ with words 1 to 4 set to zero. The open values are linked if $W_h^{\mathrm{pub}}=\mathsf{x}^h$ for both $h$, and $`\mathsf{P}:=\mathsf{P}_0+\mathsf{P}_1=0`$.

**Masks.** Beside the two tables, the prover commits to one random row $G$, a level-0 message over $F$. It masks the vector $f$ that goes to the tail. Its entries on the range $I_p$ below have another use: each is a *pad*, a one-time mask for one value that the prover sends. The zone of the tables has four parts, with a job for each.

| Part of the zone | What the tables' random words there mask |
| --- | --- |
| $I_q=[0,64)$ | The opened columns |
| $I_m=[64,96)$ | The message of step 7 |
| $`p^{*}=96`$ | The value $e_2$ of step 9 |
| $I_p=[97,256)$ | The pads, which $f$ would otherwise reveal |

Fix a row $`\eta^{*}<25`$, for use at $`p^{*}`$. The steps below take $63+2(\nu+8)+5+12+28+1+12$ pads, and $I_p$ has 159. This is what forces $\nu\le 11$.

### C.2 The IOP

A *padded* value is sent as value plus pad, and the verifier treats the sent value plus the pad as the message. The verifier does not know the pad, so it carries it as an unknown. Its running claim is therefore a formal expression

```math
\Gamma=\theta+\langle G,\Xi\rangle+\sum_h\langle W_h,\Omega_h\rangle,
```

in which it knows the constant $\theta$ and the weights $\Xi$ and $\Omega_h$. The IOP reduces every constraint to one linear equation in $G$ and the tables, which the tail then checks against the commitment.

An arrow marks a uniform challenge in $F$. A *plain round* is an ordinary sumcheck round, on a claim $\Gamma=g(0)+g(1)$ with $g=g_0+g_1Y+g_2Y^2$. The prover sends $(g_0,g_2)$ and gets $r$, and the verifier sets $\Gamma:=g_0+r(\Gamma+g_2)+r^2g_2$.

**Step 0: commit.** The zones (in rows below 25) and $G$ are uniform. The oracle $u[x]\in K^{53}$ lists $\mathrm{Enc}(W_h[\eta,\cdot])[x]$ for the 25 rows of each half, and the three words of $\mathrm{Enc}(G)[x]$. $\to\varrho$.

The constraints will be added up with weights made from $\varrho$ and from constants. Set $r_i=X^{2^i}/(1+X^{2^i})$ for $`i<6`$, and $`r_{6+i}=\varrho^{2^i}`$ for $`i<\nu+2`$. Half $h$ has weight $`\vartheta_h=\mathrm{eq}(r_{*},h)`$, where $`r_{*}=\varrho^{2^{\nu+2}}`$. The lanes are weighted by powers of $\mu=\varrho^{2^{\nu+3}}$.

**Step 1: take the bit constraints 64 at a time.** This is the univariate skip of [Gruen](https://eprint.iacr.org/2024/108). Index the bit constraints by $`(\iota,\xi)\in\mathcal{D}\times\{0,1\}^{\nu+8}`$, where $\iota$ and $`\xi_{<8}`$ name a matrix row and $`\xi_{\ge 8}`$ a block. Let $a_h(Y,\xi)$ interpolate $\mathsf{A}z_h$ over $\mathcal{D}$, and likewise $b_h$ and $c_h$. Put

```math
\Pi_h(Y)=\sum_{\xi}\mathrm{eq}(r,\xi)(a_hb_h+c_h)(Y,\xi),\qquad\Pi=\sum_h\vartheta_h\Pi_h.
```

For valid halves $\Pi$ vanishes on $\mathcal{D}$, so $s_6$ divides it. Send padded the 63 coefficients of $R=\Pi/s_6$. $\to z$. Set $\Gamma=s_6(z)R(z)$.

**Step 2: run the sumcheck on every variable but the owner.** The bit constraints now join the lanes as $`a_{0,h}=a_h(z,\cdot)`$, and likewise $`b_{0,h}`$ and $`c_{0,h}`$. Put

```math
\Psi_h=\sum_{l\le 2}\mu^l(\tilde{a}_{l,h}\tilde{b}_{l,h}+\tilde{c}_{l,h}),\qquad\Psi=\sum_h\vartheta_h\Psi_h,
```

where lane 1 reads variables $6,7,\ldots$ and lane 2 reads $3,4,\ldots$. For $i=0,\ldots,\nu+7$, let $`g(Y)=\sum_{\xi''}\mathrm{eq}(r_{>i},\xi'')\Psi(\xi_{<i},Y,\xi'')`$, send padded its coefficients $(g_1,g_2)$, $\to\xi_i$, and add $(r_i+\xi_i)g_1+(r_i+\xi_i^2)g_2$ to $\Gamma$. From here on, $`a_{l,h},b_{l,h},c_{l,h}`$ and $\Psi_h$ are values at the point $\xi$. The claim is $\Gamma=\vartheta_0\Psi_0+\vartheta_1\Psi_1$.

**Step 3: separate the halves.** A second combination, $\phi_0=\Psi_0+\Psi_1$, turns this claim into one for each half. Each half has three products left, and owns six pads $`\dot{a}_{l,h},\dot{b}_{l,h}`$ with which to mask their factors. The verifier will multiply the masked factors, so the prover first fixes the extra terms that the pads will produce. Send padded $\phi_0$ and, for both $h$,

```math
\phi_{1,h}=\sum_l\mu^l(a_{l,h}\dot{b}_{l,h}+b_{l,h}\dot{a}_{l,h}),\qquad\phi_{2,h}=\sum_l\mu^l\dot{a}_{l,h}\dot{b}_{l,h}.
```

$\to\lambda_1$.

**Step 4: check the products and join the halves.** Send the masked factors $`a_{l,h}^{+}=a_{l,h}+\lambda_1\dot{a}_{l,h}`$ and $`b_{l,h}^{+}=b_{l,h}+\lambda_1\dot{b}_{l,h}`$. $`\to(\alpha,\xi_{*})`$. Half $h$ gets the new weight $`\psi_h=\mathrm{eq}(\xi_{*},h)`$. Let $E_h$ be the sum of these nine expressions, each times its coefficient.

| Coefficient | Expression |
| --- | --- |
| $1$ | $`\sum_l\mu^l(c_{l,h}+a_{l,h}^{+}b_{l,h}^{+})+\lambda_1\phi_{1,h}+\lambda_1^2\phi_{2,h}`$ |
| $\alpha,\alpha^2$ | $`a_{0,h}^{+}+a_{0,h}+\lambda_1\dot{a}_{0,h}`$, and the same for $b$ |
| $\alpha^3,\ldots,\alpha^7$ | In a fixed order, the four like expressions for $l=1,2$, and $`\tilde{\mathsf{L}}_h(\xi_{\ge 6})`$ |
| $\alpha^8$ | $`\sum_i\mathrm{eq}(\xi_{<3},i)(W_{h,i}^{\mathrm{pub}}+\mathsf{x}_i^h)`$ |

For an honest prover the first expression is $\Psi_h$ and the others are zero. Also $`\Gamma+(r_{*}+\xi_{*})\phi_0=\psi_0\Psi_0+\psi_1\Psi_1`$. So the equation to check is

```math
\Gamma+(r_{*}+\xi_{*})\phi_0+\psi_0E_0+\psi_1E_1+\alpha^9\tilde{\mathsf{P}}(\xi_{\ge 6})=0.
```

The ports are compared in its last term, and nowhere else. The only products left are of the masked factors, so the equation is linear in everything that the verifier does not know.

Solve the equation for the part that reads single bits, $`\sum_h\psi_h(c_{0,h}+\alpha a_{0,h}+\alpha^2b_{0,h})=\langle\mathsf{M},\bar{z}\rangle`$, and call the other side $\Gamma$. Here $`\bar{z}=\sum_{h,\beta}\psi_h\,\mathrm{eq}(\xi_{\ge 8},\beta)z_{h,\beta}`$. The vector $\mathsf{M}$ combines the rows of $\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C}$, weighting each by the Lagrange coefficient of its $\iota$ at $z$, times $`\mathrm{eq}(\xi_{<8},\cdot)`$.

**Step 5: remove the matrices.** Run fourteen padded plain rounds on $\tilde{\mathsf{M}}\widetilde{\bar{z}}$, with challenges $r'$. Three variables index $\mathrm{low}$, five the row and six the bit within a word. Put $v_1=\tilde{\mathsf{M}}(r')$, $`\epsilon_i=\mathrm{eq}(r'_{8..13},i)`$, $`u^{\mathrm{row}}=r'_{3..7}`$ and $`u^{\mathrm{pos}}=(r'_{<3},\xi_{\ge 8})`$. The claim is now $v_1\langle\epsilon,S\rangle=\Gamma$, where $S_i$ is a weighted sum of bit $i$ of the words of both halves, off the zone:

```math
S_i=\sum_{h,\eta,p}\psi_h\,\mathrm{eq}(u^{\mathrm{row}},\eta)\,\mathrm{eq}(u^{\mathrm{pos}},p)W_h[\eta,p]_{(i)}.
```

**Step 6: prepare a mask for $S$.** The mask is a like sum over the random words on $I_m$. There let $`\varpi_h(\eta,p)=\psi_h\,\mathrm{eq}(u^{\mathrm{row}},\eta)\,\mathrm{eq}(u_{<5}^{\mathrm{pos}},p-64)`$, and put $`O_i=\sum\varpi_hW_h[\eta,p]_{(i)}`$. Let $`w^{*}=W_0[\eta^{*},p^{*}]+W_1[\eta^{*},p^{*}]`$, which brings position $`p^{*}`$ into the claim. Send padded $`\phi_3=\langle\epsilon,O\rangle+w^{*}`$. $\to\lambda_2$.

**Step 7: pass from bits to words.** The claim is about bits, but the commitment is to words. The ring switch of [Diamond and Posen](https://eprint.iacr.org/2024/504) converts it, here in the form of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which they describe. Send $S'=S+\lambda_2O\in F^{64}$. $\to(\sigma',\sigma'')$. Put $\sigma_j=\sigma'$ for $`j<32`$, and $\sigma_j=\sigma''$ otherwise. Let $`\mathrm{wt}_h`$ be the weight of step 5 off the zone, $\lambda_2\varpi_h$ on $I_m$, and 0 elsewhere. Add the two equations

```math
v_1\big(\langle\epsilon,S'\rangle+\lambda_2(\phi_3+w^{*})\big)=\Gamma,\qquad\sum_{j<64}\sigma_j^{2^j}\sum_{i<64}X^i(S'_i)^{2^j}=\sum_h\sum_{j<64}\langle W_h,(\sigma_j\mathrm{wt}_h)^{2^j}\rangle.
```

The first restates the old claim, and the second ties $S'$ to the tables. Collect terms as $\sum_h\langle W_h,\Omega_h\rangle=\theta+\langle G,\Xi\rangle$.

**Step 8: fold the rows into one.** Read $W$ and $\Omega$ as tables with rows $(\eta,h)$. With $\Gamma=\theta+\langle G,\Xi\rangle$, run six padded plain rounds on $\sum_p\tilde{W}[\cdot,p]\tilde{\Omega}[\cdot,p]$: five over $\eta$ with challenges $r''$, and one over $h$ with challenge $`r''_{*}`$. A round over $h$ is harmless here, since the factor $\Omega$ is public. Put

```math
\rho_h(\eta)=\mathrm{eq}(r''_{*},h)\,\mathrm{eq}(r'',\eta),\qquad f_W=\sum_{h,\eta}\rho_h(\eta)W_h[\eta,\cdot],\qquad\Omega'=\sum_{h,\eta}\rho_h(\eta)\Omega_h[\eta,\cdot].
```

With $\theta$ and $\Xi$ as updated, the claim is $\langle f_W,\Omega'\rangle=\theta+\langle G,\Xi\rangle$.

**Step 9: mask that row with $G$.** Send the cross terms $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$. $\to\lambda_3$. Put $f=f_1=f_W+\lambda_3G$, $\Omega^1=\lambda_3\Omega'+\Xi$ and $\Gamma=e_0+\lambda_3\theta+\lambda_3^2e_2$. Now $\Gamma$ is a known value, and the claim is $\langle f,\Omega^1\rangle=\Gamma$. The folded oracle $`\bar{u}_0[x]`$ is the same combination of the entries of $u[x]$ as $f$ is of the rows.

**Tail.** The tail proves this inner product as in Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). It cuts the vector into rows, commits to them, spot-checks the previous level against them, and folds them into a shorter vector. For $l=1,\ldots,J$:

1. Row $`i<2^{k_l}`$ of $f_l$ is $p\mapsto f_l[2^{k_l}p+i]$. Send the oracle $u_l$ of the rows' encodings on $n_l$ points. $\to\zeta$.
2. Send $`y_o=\hat{f}_l(\zeta)`$ and a nonce. The *query round* on level $l-1$ draws $`g_{l-1}`$ check bits, which must be zero, one index $x_i$ per stratum, and $\gamma$.
3. Add $`\gamma\,\mathrm{ten}(\zeta)+\sum_i\gamma^{i+2}\mathrm{ten}(\omega_{x_i})`$ to $\Omega^l$, and $`\gamma y_o+\sum_i\gamma^{i+2}\bar{u}_{l-1}[x_i]`$ to $\Gamma$.
4. Run $k_l$ plain rounds on $`\tilde{f}_l\tilde{\Omega}^l`$. Folding with their challenges gives $`f_{l+1}`$, $\Omega^{l+1}$ and $`\bar{u}_l`$.

Finally, send the $n_f$ entries of $`f_{J+1}`$ and a nonce, run the query round on level $J$ without the $\zeta$ terms, and run $m_J$ plain rounds. The verifier accepts if and only if the two folded values multiply to $\Gamma$, except that it also rejects $z\in\mathcal{D}$ and zero challenges in the tail's plain rounds. The nonce for level $l$ is the least one below $2^{g_l+8}$ that zeroes the check bits.

**Shares.** So far we have described one prover. To split it, let holder $h$ draw its own zone and a row $G_h$, and put $G=G_0+G_1$. The row $G_h$ is uniform, except that it is zero at the six pads owned by the other half. Step 3 multiplies those pads by secrets, so their owner must know them whole.

Holder $h$'s segment has 28 words: its 25 encoded rows, followed by $\mathrm{Enc}(G_h)[x]$. For its share of each message, and for $f^h$, it runs the honest prover as if the other half's table were zero and $G=G_h$. It computes all the weights itself, from the challenges and both circuits.

A malicious finisher could pick a challenge that switches off a mask. With $\lambda_1=0$, for example, step 4 would send the factors in the clear. So holder $h$ stops unless these tests pass, for its own $h$.

| Before sending | Test |
| --- | --- |
| Step 4 | $\lambda_1\ne 0$ |
| Step 7 | $v_1\lambda_2\ne 0$, and the $\varpi_h(\eta,p)$ with $`\eta<25`$ span $F$ over $`\mathbb{F}_2`$ |
| Step 9 | $`\Omega'[p^{*}]\ne 0`$, and the $\rho_h(\eta)$ with $`\eta<16`$ span $F$ over $K$ |
| $f^h$ | $\lambda_3\ne 0$ |
| The opened segments | There is one index per stratum |

The prototype also stops at once if $`r_{*}`$ or $`\xi_{*}`$ is 0 or 1, or if $z\in\mathcal{D}$.

B's chain has three calls, which take 12, 8 and 8 words of its segment, so the last one holds rows 20 to 24. A's salted string has 40 words and takes 5 calls.

### C.3 Tools

Soundness and privacy both rest on a few identities about these steps. Most come from the unsplit proof. The new one is (f), which turns the claim after step 2 into a claim $\Gamma_h$ for each half. For an honest prover, $\Gamma_h=\Psi_h$.

**Lemma 6 (algebra of the steps).**

- (a) In a round of step 2, the new claim is $\bar{g}(\xi_i)$, where $\bar{g}$ is the quadratic with the sent coefficients and $(1+r_i)\bar{g}(0)+r_i\bar{g}(1)=\Gamma$.
- (b) In a plain round it is $\bar{g}(r)$, now with $\bar{g}(0)+\bar{g}(1)=\Gamma$. If the message is that of $g$ and $\Gamma=g(0)+g(1)+\delta$, this is $g(r)+r\delta$. In both kinds of round, a wrong claim becomes right for at most two challenges.
- (c) $\langle f_W+\lambda G,\lambda\Omega'+\Xi\rangle=\langle f_W,\Xi\rangle+\lambda(\langle f_W,\Omega'\rangle+\langle G,\Xi\rangle)+\lambda^2\langle G,\Omega'\rangle$.
- (d) For every table, the second equation of step 7 holds with the true $S'$.
- (e) If $\delta\in F^{64}$ and $\sum_iX^i\delta_i^{2^j}=0$ for all $`j<64`$, then $\delta=0$.
- (f) Put $`\Gamma_0=\Gamma+r_{*}\phi_0`$ and $`\Gamma_1=\Gamma+(1+r_{*})\phi_0`$. Then $\sum_h\vartheta_h\Gamma_h=\Gamma$ and $`\sum_h\psi_h\Gamma_h=\Gamma+(r_{*}+\xi_{*})\phi_0`$. Also $`\vartheta_h+r_{*}+\xi_{*}=\psi_h`$.
- (g) For given circuits, the weights $\Xi,\Omega_h,\Omega'$ depend only on the challenges. $\Xi$ vanishes off $I_p$, each $\Omega_h$ vanishes on $I_q\cup I_p$, and $`\Omega'[p^{*}]=v_1\lambda_2\,\mathrm{eq}(r'',\eta^{*})`$.

*Proof.* The coefficients of $\bar{g}$ are $\Gamma+r_i(g_1+g_2),g_1,g_2$ in (a), and $g_0,\Gamma+g_2,g_2$ in (b), where $g(0)+g(1)=g_1+g_2$. Two different quadratics agree at most twice. For (c) and (f), expand. For (d), squaring is additive and fixes bits, and $`\sum_iX^i\omega_{(i)}=\omega`$.

(e) Taking $2^j$-th roots puts $\delta$ in the kernel of the matrix $((X^i)^{2^j})$. A relation among its rows would be a nonzero additive polynomial of degree at most $2^{63}$ that vanishes on all of $K$. So the matrix is invertible.

(g) Every update multiplies pads and words by functions of the challenges, and the only products of messages are of unpadded sent values. $\Omega_h$ is a sum of circuit terms off the zone, a term that vanishes where $`\mathrm{wt}_h`$ does, and $v_1\lambda_2$ at $`(\eta^{*},p^{*})`$. The two weights $`\mathrm{eq}(r''_{*},h)`$ sum to 1. $\square$

A cheating prover's oracle need not be a codeword, and may be fairly close to several. So we work with a list of them. Fix a level, drop its index, and choose an integer *threshold* $A\le n$ with $A^2>nD$. For an oracle $v$ with several rows, the *list* $\Lambda(v)$ holds the tuples of messages whose encodings agree with $v$ on a common set of at least $A$ positions. We use three facts, which are Lemmas 1, 2a, 2b and 3 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md).

- **Fact 1 (Johnson bound).** $|\Lambda(v)|\le L=\lfloor n(A-D)/(A^2-nD)\rfloor$.
- **Fact 2 (mutual correlated agreement).** A *certificate* for $(n,D,A)$, three integers that satisfy the inequalities of Lemma 2a there, gives a bound $B'$ that is independent of the number of rows. For all but $B'$ values $r$, each member of $\Lambda(v+rv')$ is $f+rf'$ for a pair $(f,f')\in\Lambda(v,v')$ with the same full agreement set. This also covers a fold $(1+r)v+rv'$ beside which other rows are carried unchanged.
- **Fact 3 (stratified positions).** If one uniform position is drawn from each stratum, they all fall inside a given set of at most $A-1$ positions with probability at most $((A-1)/n)^t$.

Fact 2 says that a random combination of rows almost never creates a nearby codeword that the rows did not already explain. [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) proved correlated agreement up to the Johnson bound in their work on proximity gaps, and [Haböck](https://eprint.iacr.org/2025/2110) extended it to the mutual form. Up to a little slack, our $B'$ is the bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056).

### C.4 Soundness of the IOP

Each member of the list is a candidate for what the prover committed. If a candidate is not a witness, the verifier's claim is false for it, and each challenge is very unlikely to make a false claim true.

The split offers a cheat one new hope, that an error in one half might cancel an error in the other. By lying about $\phi_0$, the prover can indeed move error between the two claims $\Gamma_h$. But it cannot make both true, and the weights $\psi_h$ that recombine them are drawn afterward.

**Theorem 6 (round errors).** Choose a threshold $A_l$ with a certificate at each level. Let $L_l$ and $`B'_l`$ be the bounds of Facts 1 and 2, and put $`L_{J+1}=1`$. Then condition (K) holds with these errors.

| Challenge | Error |
| --- | --- |
| $\varrho$ | $3\cdot 2^{\nu+3}L_0/q$ |
| $z$ | $126L_0/q$ |
| Each $\xi_i$, $\lambda_1$ and each $`r'_i`$ | $2L_0/q$ |
| $`(\alpha,\xi_{*})`$ | $9L_0/q$ |
| $\lambda_2$ | $L_0/q$ |
| $(\sigma',\sigma'')$ | $2^{31}L_0/q$ |
| A fold of level $l$, including steps 8 and 9 for $l=0$ | $`(B'_l+2L_l)/q`$ |
| $\zeta$ after $u_l$ | $`\binom{L_l}{2}D_{l-1}/q`$ |
| The query round on level $l$ | $`2^{-g_l}[((A_l-1)/n_l)^{t_l}+(t_l+1)L_{l+1}/q]`$ |
| Each of the last $m_J$ rounds | $2/q$ |

*Proof.* After each challenge we define *candidates*, and say which of them are *live*. We choose the sets $\mathrm{Bad}$ so that, without bad challenges, every live candidate has a live *parent* among the candidates of the round before.

Read $u$ as 64 rows over $K$, of which 14 are zero, and one row over $F$. Through step 7 the candidates are the $(W_0,W_1,G)\in\Lambda(u)$, and each is its own parent. By interpolation the $W_h$ are over $K$ and their zero rows are zero. A candidate fixes all pads, and hence all messages and $\Gamma$. So it suffices to bound the challenges that bring one non-live candidate to life, and multiply by $L_0$.

Before $\varrho$, a candidate is live if it is a witness. Call $`\mathsf{L}_h`$, $W_h^{\mathrm{pub}}+\mathsf{x}^h$ and $\mathsf{P}$ the *side tables*, and let $`\Theta=\sum_h\vartheta_h\sum_{l\ge 1}\mu^l\widetilde{\mathrm{err}}_{l,h}(r_{\ge 6})`$ collect the lanes' errors.

*After $\varrho$,* live means that $\Pi(\iota)+\Theta=0$ on $\mathcal{D}$ and the side tables vanish. A nonzero side table keeps a candidate non-live, so suppose that (bits) or (lanes) fails. Since $r_i/(1+r_i)=X^{2^i}$, the weight $`\mathrm{eq}(r_{<6},w)`$ is a nonzero constant times $X^w$, which packs 64 constraints into a word. So $\Pi(\iota)$ is the extension at $`(r_{\ge 6},r_{*})`$ of a table on $(\xi',h)$ whose entries vanish only if all 64 constraints hold. Distinct monomials in these $\nu+3$ variables become distinct powers of $\varrho$ below $2^{\nu+3}$, and $\mu^l$ shifts the lanes to disjoint ranges. So for some $\iota$ we get a nonzero polynomial in $\varrho$ of degree below $3\cdot 2^{\nu+3}$.

*After $z$,* live means that $\Gamma=\Pi(z)+\Theta$ and the side tables vanish. The error $s_6R+\Pi+\Theta$ has degree at most 126, and is nonzero somewhere on $\mathcal{D}$.

*After $\xi_i$,* live means that $\Gamma$ is the remaining weighted sum of $\Psi$, and that the side tables, partially evaluated, vanish. At the start this is the previous condition, because the weights sum to 1 over the variables that a lane ignores. For a wrong $\Gamma$, use Lemma 6(a). A nonzero side table gives a nonzero entry of degree at most 1 in $\xi_i$.

*After $\lambda_1$,* live means that the side tables vanish at $\xi$ and that $`\delta_{0,h}+\lambda_1\delta_{1,h}+\lambda_1^2\delta_{2,h}=0`$ for both $h$. Here $`\delta_{0,h}=\Gamma_h+\Psi_h`$, and $`\delta_{1,h},\delta_{2,h}`$ are the errors in $`\phi_{1,h},\phi_{2,h}`$. If $\Gamma\ne\Psi$, then $`\sum_h\vartheta_h\delta_{0,h}\ne 0`$ by Lemma 6(f), whatever $\phi_0$ is. So some $`\delta_{0,h}\ne 0`$, and its quadratic has at most two roots.

*After $`(\alpha,\xi_{*})`$,* live means that the equation of step 4 holds. By Lemma 6(f), its error is

```math
E'_0+\xi_{*}(E'_0+E'_1)+\alpha^9\tilde{\mathsf{P}}(\xi_{\ge 6}),
```

where $`E'_h=\Gamma_h+E_h`$ has degree at most 8 in $\alpha$. This is the zero polynomial only if $`E'_0=E'_1=0`$ and the port term vanishes. If $`E'_h=0`$, then all $`a_{l,h}^{+},b_{l,h}^{+}`$ are true and the half's side tables vanish at $\xi$. Expanding the products then turns its constant coefficient into $`\delta_{0,h}+\lambda_1\delta_{1,h}+\lambda_1^2\delta_{2,h}`$. So a non-live candidate gives a nonzero polynomial of total degree at most 9.

*After $`r'_i`$,* live means that $\Gamma$ is the remaining sum, which at the end is $v_1\langle\epsilon,S\rangle$. Use Lemma 6(b).

*After $\lambda_2$,* live means that the first equation of step 7 holds with the true $S'$. Its error is $\delta+\lambda_2v_1\delta'$, where $\delta\ne 0$ is the previous error and $\delta'$ is the error in $\phi_3$.

*After $(\sigma',\sigma'')$,* live means that the sum of both equations holds. Let $\delta$ be the error in $S'$. By Lemma 6(d), the sum's error is a constant plus $\sum_j\sigma_j^{2^j}\sum_iX^i\delta_i^{2^j}$. If $\delta=0$, the constant is nonzero. Otherwise Lemma 6(e) leaves a nonconstant polynomial of degree at most $2^{31}$, either in $\sigma'$ or in the uniform value $(\sigma'')^{2^{32}}$.

*Folds.* After a fold the candidates are the list of the folded oracle, which in step 8 carries the row of $G$. A candidate is live if its inner product with the folded weight equals $\Gamma$. $\mathrm{Bad}$ holds the exceptional values of Fact 2, and two values for each non-live earlier candidate, by Lemma 6(b). For $\lambda_3$, Lemma 6(c) makes the error a quadratic whose middle coefficient is the previous error. Outside $\mathrm{Bad}$, each candidate is the fold of a parent, and is live only if its parent is.

*Changing levels.* Interleaving the rows of a tuple in $\Lambda(u_l)$ gives a level-$`(l-1)`$ message $f'$. After $\zeta$ these are the candidates, and live means that $`f'\in\Lambda(\bar{u}_{l-1})`$ and $\langle f',\Omega^l\rangle=\Gamma$. Call $\zeta$ bad if two candidates agree at it. Otherwise at most one, $`f^{*}`$, fits $y_o$.

After the query round, live means that the updated claim holds. If $`f^{*}\notin\Lambda(\bar{u}_{l-1})`$, Fact 3 bounds the probability that all the positions fall inside its agreement set. Outside that event, a non-live candidate violates the old claim, the equation at $\zeta$ or an equation at some $x_i$. So its error is a nonzero polynomial in $\gamma$ of degree at most $`t_{l-1}+1`$. The check bits give the factor $`2^{-g_{l-1}}`$. At the last level the only candidate is $`f_{J+1}`$.

*Extraction.* Acceptance makes $`f_{J+1}`$ live, so its line of parents ends in a witness. The extractor follows that line. It encodes $`f_{l+1}`$, finds the agreement set with $`\bar{u}_l`$, and interpolates the rows of $u_l$ there, as Fact 2 allows. $\square$

### C.5 The split conditions

Now to privacy. The zone and the row $G$ are laid out so that each share or opening either has a mask of its own or follows from things that do. The share of $e_0$ is the exception. It follows from the others only through the verifier's final equation, and on one holder's shares that equation is off by the defect.

**Theorem 7 (the split meets the conditions).** Both holders satisfy (A), (M), (L), (S) and (U), with $e^h$ the share of $e_0$ and with the defect

```math
\delta_h=\lambda_3\,r''_{*}\prod_ir''_i\prod_ir'_i\cdot\big(\psi_h\alpha^8\,\tilde{W}_h^{\mathrm{pub}}(\xi_{<3})+\alpha^9\,\tilde{\mathsf{P}}_h(\xi_{\ge 6})\big).
```

B satisfies (Q) with $\ell=320$, and honest proofs satisfy the final equation.

For good $c$, a holder's outputs are distributed as follows, in the order sent. The shares of steps 1 to 9 are jointly uniform, except that they are zero at the other half's coordinates of step 4. Then $f^h$ is uniform subject to one linear equation, whose constant contains $\delta_h$. The opened words of the 25 rows are uniform, and the rest is determined.

*Proof. (A).* Every unpadded value of steps 1 to 4 is a sum of one term per half. That term reads only the half's table and its own six pads, where $G=G_h$, and vanishes when they are zero. From step 5 on, every value is additive in $(W_0,W_1,G)$. Pads add, and $G$ is uniform since each entry has a uniform summand.

*(U).* Since $\chi_0=1$, the random words at position 0 add a uniform vector to $`\mathrm{seg}_h[x]`$.

*(M).* Fix a good $c$, and write $`f_W^h=\sum_{\eta}\rho_h(\eta)W_h[\eta,\cdot]`$, so that $f^h=f_W^h+\lambda_3G_h$. Apply Lemma 3 to the following seven blocks, using Lemma 6(g) to see what each output reads.

1. $W_h$ on $I_m$ masks the share of $S'$. Entry $i$ reads bit $i$ of these words with the weights $\lambda_2\varpi_h$, which span $F$ over $`\mathbb{F}_2`$.
2. $W_h$ at $`p^{*}`$ masks $\varphi=\langle f_W^h,\Omega'\rangle$, which stands in for the share of $e_2$. It is $`\Omega'[p^{*}]f_W^h[p^{*}]`$ plus terms in the witness and block 1.
3. The half's own six pads mask $`a_{l,h}^{+}`$ and $`b_{l,h}^{+}`$, since $\lambda_1\ne 0$.
4. The rest of $G_h$ on $I_p$ masks the padded shares, with a pad for each. Their unpadded values read only the witness and blocks 1 to 3, because both $\Omega_0$ and $\Omega_1$ vanish on $I_q\cup I_p$.
5. $W_h$ on $I_p$ masks $f^h$ on $I_p$, since the $\rho_h(\eta)$ span $F$ over $K$.
6. $W_h$ on $I_q$ masks the opened words of the rows. Each row gets a uniform polynomial of degree below 64, evaluated at $t\le 63$ distinct points.
7. $G_h$ off $I_p$ masks $f^h$ off $I_p$, since $\lambda_3\ne 0$.

These outputs are the free values $y^h$. They determine the share of $e_2$, which is $e_2^h=(\langle f^h,\Omega'\rangle+\varphi)/\lambda_3$. They also determine the last entry of an opened segment, which is $`(\mathrm{Enc}(f^h)[x]+\sum_{\eta}\rho_h(\eta)\,\mathrm{seg}_h[x]_{\eta})/\lambda_3`$.

If the holder stops before step 9, use blocks 1 to 4 with only the outputs sent, since each test came before the message that it guards. If it stops later, get a good vector by replacing $\lambda_3$ with 1, or $\mathcal{X}$ with good positions.

*(L).* Run the verifier's updates on holder $h$'s sent shares alone, with $\mathsf{x}^0$ and $\mathsf{x}^1$ replaced by zero. This gives a constant $\theta^h$, a function of $(c,y^h)$. We follow the error in this claim when the other half's table is zero and $G=G_h$.

By (bits), $s_6$ divides $\Pi_h$, and by (lanes) the claim after step 1 is the weighted sum of $\vartheta_h\Psi_h$. By Lemma 6(a), it is $\vartheta_h\Psi_h$ after step 2. The share of $\phi_0$ is $\Psi_h$, so by Lemma 6(f) the first two terms of the equation in step 4 give $\psi_h\Psi_h$. The first expression of $E_h$ equals $\Psi_h$ and cancels this, the next seven vanish, and $`E_{1-h}=0`$. That leaves the public words and the ports, so the error is the bracket in $\delta_h$.

Each of the 20 plain rounds of steps 5 and 8 multiplies the error by its challenge, by Lemma 6(b). Step 7 keeps it, since the copies of $\lambda_2\langle\epsilon,O\rangle$ and $`\lambda_2w^{*}`$ cancel and Lemma 6(d) holds. Lemma 6(c) then gives

```math
\langle f^h,\Omega^1\rangle=e^h+\lambda_3\theta^h+\lambda_3^2e_2^h+\delta_h.
```

*(S) and completeness.* For linked open values, the port terms cancel from $\delta_0+\delta_1$, and the rest reads $\mathsf{x}$. The verifier's $\theta$ is additive in the shares, since each product $a^{+}b^{+}$ stays within one half, and its terms in $\mathsf{x}$ contribute $\delta_0+\delta_1$ to $\lambda_3\theta$. So the two holders' equations add up to $\langle f,\Omega^1\rangle=\Gamma$, for all challenges, and the tail keeps a true claim true.

*The order sent.* Given $f^h$, the values $\varphi$ and $e_2^h$ determine each other, so the earlier shares, $e_2^h$ and $f^h$ are jointly uniform. Since $`\Omega^1[p^{*}]=\lambda_3\Omega'[p^{*}]\ne 0`$, the displayed equation makes $e^h$ uniform given the other shares, and $f^h$ is then uniform on a hyperplane.

*(Q).* We change the masks so as to move an unopened column and nothing that has been sent. The shares of steps 1 to 9 read neither $W_h$ nor $G_h$ on $I_q$. Let $Z$ be the product of $`Y+\omega_{x'}`$ over the positions $x'$ opened so far. It has degree at most 63, so it is a vector on $I_q$ over $K$. For $a\in K^{25}$, add $`a_{\eta}Z`$ to row $\eta$, and if $f^h$ was sent, add $`\lambda_3^{-1}\sum_{\eta}\rho_h(\eta)a_{\eta}Z`$ to $G_h$. This permutes the choices of masks and fixes all outputs so far. At an unopened $x$ it shifts the rows' words by $Z(\omega_x)a$, where $Z(\omega_x)\ne 0$. So those words are uniform given the outputs, and five of them enter B's last call. $\square$

The theorem shows how little a session reveals. We can imitate a holder's outputs by sending uniform shares, asking once for $\delta_h$ when $\lambda_3$ arrives, drawing $f^h$ from the hyperplane, opening uniform rows, and stopping on the same tests. By Lemma 1, no strategy can tell the difference. So once the proof of Theorem 2(a) or Theorem 3 has replaced the digests, a session depends on $W_h$ only through that one field element and, for the finisher, $\mathsf{x}$. This concerns only the proving, since the owners exchange the ports themselves beforehand.

Honest runs almost never stop. The proof of Lemma 6 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) bounds the probability by $204/q$ for uniform challenges, $z\in\mathcal{D}$ included. That count carries over, since it uses only rows below 16, and the factors $\psi_h$ and $`\mathrm{eq}(r''_{*},h)`$ merely scale the spans. Ruling out 0 and 1 for $`r_{*}`$, $`\xi_{*}`$ and $`r''_{*}`$ adds $6/q$, for a total below $2^{-184}$.

**Reusing masks.** B's share $f^1$ is a combination of its rows under the one-time pad $G_1$, and it fails as one-time pads do. Two answers that differ only in $\lambda_3$ give away $G_1$, and more answers give away the rows. So a malicious A can attack our own protocol if B's session is forked or its random generator has failed.

**Proposition 8 (B needs fresh randomness).** Let B run 26 sessions from the same $(W_1,G_1)$, with independent uniform $`(r'',r''_{*},\lambda_3)`$. The probability that it sends $f^1$ in all of them, and these vectors do not determine $W_1$, is at most $151/q$.

*Proof.* At each position the answers are 26 linear equations in 25 words of $W_1$ and one entry of $G_1$. An equation's coefficients are the $\rho_1(\eta)$ and $\lambda_3$. As polynomials in the challenges these 26 are linearly independent and of degree below $q$, so some 26 choices of challenges give an invertible matrix. The determinant is therefore a nonzero polynomial, of degree at most $25\cdot 6+1$. $\square$

It would not help B to check that the challenges come from Fiat–Shamir. A finisher that repeats $n_A$, draws new masks for itself and is otherwise honest gets new random challenges each time. Nor does it need 26 sessions, since an equation over $F$ is three over $K$. Ten random answers gave full rank in each of [three trials](../../code/wallets/segmented-hash-proof/shapes.out). With chosen challenges, [our test](../../code/wallets/segmented-hash-proof/split/src/views.in) recovers every word that B's half hashes from four answers.

**Walking away early.** A B that quits before the release has had only challenges in return for its shares. With a random oracle these tell it nothing, not even A's statement.

**Proposition 9 (nothing before the release).** Let $H$ be a random oracle as in Section B.1, and let one session of A use true randomness. Take any two locally valid witnesses for which the session uses the same tweaks, even with different statements and ports. If other parties and sessions make $Q$ classical queries, then what A sends up to and including $\mathcal{X}$ distinguishes the two witnesses with advantage at most $2Q/2^{256}$.

*Proof.* The idea is that the transcript absorbs something unguessable twice, once before the first challenge and once at the start of the tail. Call these calls of A *hidden*, each with all its squeeze blocks, as $H$ bundles them:

- the last call of round 0;
- the chain of leaf 0 at level 1, whose first call holds rows 0 to 3, then its path up the tree and the whole chain over the roots;
- the call that absorbs that root, and the grinding calls after it, each of which absorbs $y_o$ and a nonce.

If the session stops before $f^0$, only the first exists. Change the game so that hidden calls get fresh uniform answers, which are not entered in the oracle's table. The games agree until another query equals a hidden input, and A's other calls have other tweaks.

In the changed game, give the adversary the answer of round 0 and A's shares of steps 1 to 9, from which it can make the transcript calls of those steps itself. The root and $(\tau,\varsigma)$ now influence nothing visible, and the challenges follow a strategy that is independent of A's randomness. The shares are uniform by Theorem 7 and Lemma 1, with (M) for stops, and $\mathcal{X}$ is cut from fresh answers. So the view has the same distribution for both witnesses.

Each hidden input has a part that takes any one value with probability at most $2^{-256}$, given the whole view. In round 0 it is $\varsigma$. In the leaf's first call it is four independent $F$-linear forms of $f=f^0+f^1$, which have rank at least 3 on the hyperplane of $f^0$. In the later calls it is a hidden digest, the same one for all the grinding calls. A query's tweak names one such part, so each of the two worlds costs $Q/2^{256}$. $\square$

For $N$ sessions, switch them one at a time, which gives $2NQ/2^{256}$ with the other sessions' calls counted in $Q$. With seeded randomness A also sends $n_A$. If $\mathsf{F}$ does not use the tweaks of $H$ and $`\mathrm{fr}_A`$ is uniform, the proof of Theorem 5(a) makes $n_A$ and A's randomness uniform and independent, and adds $`2\mathrm{Adv}_{\mathrm{prf}}+N^2/2^{256}`$.

### C.6 Two counts

Why does the verifier pay so little for the split? Every call of a chain after the first already spends its key slot on the previous digest, and it makes no difference whose digest that is. So cutting a chain into segments costs only the rounding at the end of each.

**Proposition 10 (calls per column).** Let holder $j$ hash $w_j$ words of its own, now counting any salt, with $w_1>4$. Then a column takes $`\lceil(w_1-4)/8\rceil+\sum_{j>1}\lceil w_j/8\rceil`$ calls.

*Proof.* The first call of holder 1 takes 12 words, and every other call takes 8 beside its key. $\square$

The ledger's circuit needs 50 rows. With the salt and $G$, an unsplit column has $8+50+3=61$ words and takes 8 calls, the last of which holds a single word. In the split each half has a share of $G$, so B has 28 words and A has 36, and they take $3+5=8$ calls too. That tie is luck: an unsplit column of 49 rows would take 7. Salting B gives $4+5=9$. So does a format that keeps data out of key slots, against 8 for the unsplit column.

Could we have left the format alone, and had the two owners divide the calls of the unsplit column between them? The trouble is that one of them would see enough words, in enough columns, to cancel the salts.

**Proposition 11 (the unsplit column cannot be shared in the clear).** Let two parties compute the honest digests of the 61-word leaves $`(\mathrm{salt}_x,u[x]+T\,\mathrm{salt}_x)`$, with each call made by a party that knows its input. Let $T$ be public and $3n/14\ge N_0$. Then one party learns five independent $K$-linear combinations of the 50 rows, at every position.

*Proof.* Seven calls per column hold at least 8 words each. However they are divided, at least $\binom{3}{2}+\binom{4}{2}=9$ pairs of them go to the same party. There are 42 choices of a party and a pair, so some choice occurs in at least $3n/14$ columns. That pair holds 16 words that are independent linear forms in $`(\mathrm{salt}_x,u[x])`$, the same forms for all $x$. In their span, the forms that ignore the 8 words of salt and the 3 of $G$ have dimension at least 5. Each is a codeword known at $N_0$ points, so interpolation gives its message. $\square$

Whether this is a leak depends on whether the party could already predict those combinations.

## D. The ledger relation for two owners

The proof system needs a relation written in two halves. Here is one for payments. It is a variant of Sections 3 to 8 and 10 of [the registry design's specification](../systems/registry-specification.md), which we call just *the specification*. Letters in this section are local to it.

Splitting the amounts is easy. Say that A spends a note (a shielded coin) worth 10 and B one worth 5, and that their outputs are worth 7 and 8. A's half proves $10=7+3$, B's half proves $5+3=8$, and the *carry* 3 is a port.

Splitting the authority takes more care. Each owner has a *device*, which holds its key and signs what its user approves. That device must approve its own half without seeing the other. Yet the same circuit has to serve a solo spender, whose account may need two signatures. So we put one signature check in each half, and a hidden bit says whether the two checks serve one account or two.

### What we inherit

**Parts.** A transaction has *parts*, each with one wallet proof. Part $i$ has $`\sigma\in\{2,4,8\}`$ *slots* for inputs, and $`\omega\in\{2,4,8,32\}`$ outputs. A device approves a range $[\mathrm{lo},\mathrm{hi}]$ of parts at once.

**Policies.** A note's address hashes the root $\mathrm{pol}$ of a *policy*, a small Merkle tree of the ways to spend it. A policy leaf names two keys $`\mathrm{ak}_1,\mathrm{ak}_2`$, and the dates when it is *live*. A single signer names one key twice. Each key has a fixed type: a *direct* key signs only payments, and a *chain* key signs only certificates for a delegate's direct key.

**Slots.** A slot is a spend, a dummy or a *checkpoint*, which proves an old note unspent up to some epoch (a period of the chain) so that another slot can resume from there. A slot may resume from the previous slot, if that is a checkpoint with the same note key $\mathrm{mk}$ and epoch $c'$. Every slot publishes an *entry*, its nullifier data, which for a given note evolves over the epochs. A spend has a *spent leaf*, the hash in the ledger's tree that fixes the note and any fee deducted from it. In other slots the spent leaf and the value are 0, and the entry derives from a dummy key.

**Outputs.** An output is either a note commitment, which has a field $`\mathrm{sp}\in\{0,\mathrm{pol}\}`$, or a *checkpoint string* that records the checkpoint of the slot paired with it. A part can also pass such a string to the next. (The specification calls that a port, though unlike ours it is on chain.)

**Values.** A value is below $2^{51}$, and counts in coordinate 0 (the native coin) or coordinate 1 (a hidden asset $`a^{*}`$). A part passes value to the next through a *link*, a public hash of a salt, $`a^{*}`$ and a carry for each coordinate. Carries are offset by $2^{62}$ and lie below $2^{63}$, and both equal $2^{62}$ if the link is absent.

**Fees.** The fee comes out of output 0. It is set by a *ladder*, a hash chain $w_k,\ldots,w_0$ whose top is a salted commitment to the spent leaves. So signing $w_0$ fixes what is spent, and revealing a higher rung raises the fee, up to the cap $k\le 8$.

**Public data.** A part's *header* has 49 words: its class, $\sigma$, $\omega$, flags, $i$, the expiry epoch, the fee base, the public outflow $\mathrm{pub}$, anchor data, $w_0$, the sighash, and the incoming and outgoing links and checkpoint strings. The *sighash* is the digest that devices sign. It covers the expiry, the data of public (transparent) coins and, for every part in order, its $\sigma$, $\omega$, $\mathrm{pub}$, fee base, outputs, outgoing link, memo and $w_0$. The memo holds a *log*, an encrypted record from which a restored wallet recovers the part.

**Validators** compute the sighash and each statement digest outside the circuit, from one transaction. They check that $`|\mathrm{pub}|<2^{51}`$, and take the incoming link of part $i$ to be the outgoing link of part $i-1$.

### The split relation

Half $h$ has $\sigma/2$ slots, $\omega/2$ outputs, a salt $\theta_h$, a policy root $`\mathrm{pol}_h`$ with one live leaf opened, one signature check and a trapdoor bit. We write $(h,j)$ for its slot or output $j$, so that $(B,0)$ is B's first. The hidden bit $m$ is 1 for one owner and 0 for two.

**Digests.** Two hashes span both halves, the statement digest $d$ and the ladder's top $E$. Each is passed along, as a column is.

- $d_B$ chains the header, B's entries and B's outputs. In another domain, $d$ chains (class, $\sigma,\omega$), $d_B$, A's entries and A's outputs.
- $`\mathrm{st}_h`$ chains (class, $\sigma,\omega$, the cap, $\mathrm{lo},\mathrm{hi}$, the kinds of its slots, $h+2m$), $\theta_h$ and $`\mathrm{pol}_h`$, where the cap is $k$ for A and 0 for B. Its first call takes the eight words of the tuple under a constant key, and its second takes $\theta_h$ and $`\mathrm{pol}_h`$. Then $E_B$ continues $`\mathrm{st}_B`$ with B's spent leaves, and $E$ continues $`\mathrm{st}_A`$ with A's spent leaves and $E_B$.

A proves that $w_k=E$ and $`w_j=H_{\mathrm{lad}}(j\Vert w_{j+1})`$, down to $w_0$. B never sees $E$, so only A can raise the fee, unless B can invert the ladder's hash. The dummy keys of half $h$ derive from one call on $`(\mathrm{st}_h,w_0)`$.

**Ports.** These 77 words are equal in both halves:

- the header, $m$, $\mathrm{lo}$, $\mathrm{hi}$, $`a^{*}`$, the carries $u_0,u_1$, $E_B$ and $d_B$;
- $`m\cdot(\mathrm{pol}_h,\mathrm{sub})`$, which gives a solo spender's halves the same policy and the same signing key $\mathrm{sub}$, and is zero for two owners;
- $\pi$, which B's first slot reads as its previous slot. A sets $\pi=(1,\mathrm{mk},c')$ if $m=1$ and its last slot is a checkpoint, and $\pi=0$ otherwise.

**Roles.** The spends and outputs of half $h$ use $`\mathrm{pol}_h`$, and output $(h,j)$ is paired with slot $(h,j)$. Output $(A,0)$ is a note in the native coin that covers the fee cap. A holds $\mathrm{pub}$, any transparent coins assigned to the part, and the incoming link and checkpoint string. B holds the outgoing ones. A's half checks that $\mathrm{lo}\le i\le\mathrm{hi}$, that $`u_0,u_1<2^{63}`$, and that $\mathrm{lo}=\mathrm{hi}$ if $m=0$.

**Balance.** For each coordinate $c$, modulo $2^{64}$, A's inputs plus the incoming link's carry equal its outputs plus $u_c$, plus $\mathrm{pub}$ if $c=0$. B's inputs plus $u_c$ equal its outputs plus the outgoing link's carry.

**Authority.** The message to sign is $`\mathrm{msg}=H_{\mathrm{msg}}(\text{sighash}\Vert\mathrm{lo},\mathrm{hi},1-m,0)`$. The exception is B at $m=0$, which cannot check $w_0$ without seeing A's half. It signs $`H'_{\mathrm{msg}}(\text{sighash}\Vert E_B)`$ instead, in a domain of its own.

- A's half verifies a signature on $\mathrm{msg}$ under a direct key $\mathrm{sub}$.
- B's half has a bit $\mathrm{ch}\le m$. If $\mathrm{ch}=0$, its $\mathrm{sub}$ is $`\mathrm{ak}_2`$, and the direct key $`\mathrm{ak}_1`$ signs its message. If $\mathrm{ch}=1$, then $`\mathrm{ak}_1=\mathrm{ak}_2`$ is a chain key, which signs a hash of $\mathrm{sub}$, $`\mathrm{pol}_B`$ and an unexpired date, in a third domain.
- If $m=0$, both policy leaves have $`\mathrm{ak}_1=\mathrm{ak}_2`$, and A's $\mathrm{sub}$ is its $`\mathrm{ak}_2`$.

**Devices.** A device signs only after *opening* a half, that is, reading the preimages of its hashes, including its spent leaves, outputs and link.

- It signs a message with $m=1$ only after opening both halves, with $m=1$, of every part in $[\mathrm{lo},\mathrm{hi}]$, recomputing $w_0$ and writing the whole memo.
- At $m=0$, A's device opens A's half, takes $E_B$ as given and recomputes $w_0$. B's device opens B's half and recomputes $E_B$. Each sets $\mathrm{lo}=\mathrm{hi}$ to the index of the part that it opens, writes its own region of the memo, checks the memo's length, and shows the carry as an outflow or a gain.
- At $m=0$, output $(B,0)$ is B's own and has $`\mathrm{sp}=\mathrm{pol}_B`$. Devices set $\mathrm{sp}=0$ everywhere else. The specification's wallets and devices accept only $\mathrm{sp}=0$. Here they also accept the account's own policy in an own output, when they recover the note and when they open it to spend it.

**Order.** B derives its salt and computes $E_B$. With it A derives its own salt and computes $w_0$. The devices write the logs and sign. B sends $d_B$, and the two make the proof. Only then does B send its entries, and A broadcasts.

The two logs fit in the space of one. At $\sigma=\omega=2$ they take 28 bytes each, and A's also holds the 32 bytes of $E_B$. With 13 bytes of padding, that is the solo log's 101. The padding is the same for every $(\sigma,\omega)$.

**Salts.** The salt $\theta_h$ must be fresh for each draft of a transaction. Otherwise $E_B$ repeats across aborted sessions, and different partners could match them up. Theorem 5 does not cover this salt, and we derive it as Section 10 of the specification does. There a device takes the tag $t_0$ in the header of its own first output, computes the *part key* $`\mathsf{kp}=\mathrm{F}(\mathsf{log}_e;t_0)`$ under a key of its account, and gets $\theta$ as $\mathrm{F}(\mathsf{kp};\cdot)$ of a digest of the part's data. At $m=0$ each owner has such an output, $(A,0)$ or $(B,0)$, and so a part key of its own. At $m=1$ both halves use that of $(A,0)$, and every value that it gives for an output or a slot takes $(h,j)$ as input, not $j$ alone. The digest for $\theta_h$ covers the shape, $h$, and the half's output headers, spent leaves, link and log, which for A includes $E_B$. The tag is on chain, so the log needs no room for a nonce, and a host must take a new tag for every draft that it shows.

This makes the values $E_B$ look fresh. Model the calls of the chains for $`\mathrm{st}_B`$ and $E_B$, from the one that absorbs $\theta_B$ on, and the call for the dummy keys, as a random oracle. Take $N$ drafts with distinct pairs $(e,t_0)$, and a party that makes $Q$ classical queries. Let B's keys $`\mathsf{log}_e`$ be uniform in its view. (They are leaves of a key tree, whose PRG adds its usual term.) Even given the dummy keys and all that the part keys give apart from the salts $\theta_h$, it tells the $E_B$ from independent uniform strings with advantage at most $`2\mathrm{Adv}_{\mathrm{F}}+(Q+2N)N/2^{256}`$, where $`\mathrm{Adv}_{\mathrm{F}}`$ is the multi-key advantage against $\mathrm{F}$. To see this, replace $\mathrm{F}$ by random functions under the keys $`\mathsf{log}_e`$ and then under the part keys, where each use has a domain of its own. The salts are then uniform and independent of all else. Then give each draft's calls fresh answers that are not entered in the oracle's table. A draft has at most four such calls, one for $\theta_B$, two for four spent leaves and one for the dummy keys, and the input of each holds $\theta_B$ or an earlier answer of the chain, which nobody else sees. A query's tweak names one step, so the queries meet such an input with probability at most $QN/2^{256}$, and two drafts share one with probability at most $4N^2/2^{257}$.

A partner also sees B's proving sessions, whose witnesses hold $\theta_B$. To include them, first replace them by the simulator of Theorem 4(c), which reads only the open value, and compare with sessions simulated on the uniform strings. That adds the bound of Theorem 3, and with seeded randomness the terms of Theorem 5(a). Also, $\mathrm{F}$ must then resist distinguishers that hold $`s^{*}`$. B's circuit evaluates the calls that we modeled, so the oracle only sizes an assumption on BLAKE3, like the specification's assumption PRF on its chain $E$. At $N=2^{40}$ and $Q=2^{128}$, the term $(Q+2N)N/2^{256}$ [is](../../code/wallets/segmented-hash-proof/counts.out) $2^{-88}$.

### What the halves guarantee

By Theorems 1, 4(b) and 6, an accepted wallet proof yields linked inner witnesses or a preimage of zero, up to the error of Theorem 1. The next result starts from those witnesses. It says that the halves fit together into one part, and that an honest owner's half is one that its device opened.

A *collision* is two different evaluations (domain, input), with equal output, of the hashes that the split relation, the sighash or the device rules evaluate. These include the inherited ones for policies, notes, leaves, links and certificates. A *forgery* is a valid signature under an uncorrupted key on a message that its device did not sign. A policy is *honest* if each of its live leaves holds an uncorrupted key, and no live certified key is corrupt.

We also need a device to sign the very data that it opened and showed, as one *atomic* step. This is property AT of the specification, which its Section 8 derives from rule D0. Among its clauses, the device reads each item of a request once, counts a press only for the page then shown, and reads nothing after the approval. For the device rules above AT is a premise, since the derivation in that section is for the specification's rules D0 to D6, with an order of reading for whole parts. That section also shows how a malicious host could steal from a device without the rule.

**Proposition 12 (given witnesses).** Let uncorrupted devices follow the rules above, atomically. Take linked inner witnesses for a digest $d$ that a validator computed for part $i$. Suppose that no collision or forgery occurs among these witnesses and the validator's and devices' computations.

- (a) Both halves use the validator's header, entries and outputs.
- (b) Each half balances over the integers, and the part satisfies the unsplit balance rule with one $`a^{*}`$.
- (c) If slot $(B,0)$ resumes from the previous slot, then $m=1$ and A's last slot is a checkpoint with the same $(\mathrm{mk},c')$.
- (d) $w_0$ fixes $m$, both policy roots and all spent leaves.
- (e) If $`\mathrm{pol}_h`$ is honest, one of its uncorrupted devices (or a delegate's) opened half $h$ with these spent leaves, outputs, link, memo region and $m$. So the half's net change in each asset is the one that this device computed.
- (f) If output $(B,0)$ opens, without a collision, to a note with $\mathrm{sp}=\mathrm{pol}\ne 0$ for an honest $\mathrm{pol}$, then $`\mathrm{pol}_B=\mathrm{pol}`$ and (e) applies.

*Proof.* (a) The digest $d$ fixes A's data and $d_B$, which is a port. In turn $d_B$ fixes B's data and the header, which is a port too.

(b) A half has at most 4 inputs and 16 outputs, so each side of its equation lies in $(-2^{51},2^{63}+2^{56})$, where equality modulo $2^{64}$ is equality. Add the two equations, using that $u_c$ and $`a^{*}`$ are ports.

(c) Resuming needs the first word of $\pi$ to be 1, and A's rule for $\pi$ gives the rest.

(d) Follow two preimages of $w_0$ up the ladder. Different caps would equate an output of $`H_{\mathrm{lad}}`$ with the output of a chain, which is a collision. So they agree on $E$, and then on $`\mathrm{st}_A`$, A's spent leaves, $E_B$, $`\mathrm{st}_B`$ and B's spent leaves.

(e) Let $m=1$. The ports give one $\mathrm{pol}$, one $\mathrm{sub}$ and one $\mathrm{msg}$. Consider the policy leaf in B's half. Either both its keys signed $\mathrm{msg}$ and one is uncorrupted, or its single, uncorrupted key certified $\mathrm{sub}$ for this $\mathrm{pol}$, so that $\mathrm{sub}$ is uncorrupted and signed. The message has $m=1$ and $\mathrm{lo}\le i\le\mathrm{hi}$, so the device opened both halves of part $i$ under this sighash. Now use (d).

Let $m=0$. The half's policy leaf has one direct key, which is therefore uncorrupted. For A the message is $(\text{sighash},i,i,1,0)$, so the device recomputed the $w_0$ of part $i$, and (d) applies. For B the message fixes $E_B$, whose preimage names $\mathrm{lo}=\mathrm{hi}=i$, $h$, $m$, $`\mathrm{pol}_B`$ and the spent leaves.

In all cases, (a) and the sighash make the device's outputs, links, $\mathrm{pub}$, memo and $w_0$ those of part $i$. The spent leaves and commitments then fix the assets and values.

(f) With no collision, the witness opens that output to the same note, and the rule for outputs forces $`\mathrm{sp}=\mathrm{pol}_B`$. $\square$

Part (f) is why B marks its first output. After a restore, a wallet normally trusts a log only if it can recompute $w_0$ from it. A can still do that. B cannot, so it checks $\mathrm{sp}$ instead.

Proposition 12 is our evidence that the ledger's theorems survive the split.

**Conjecture (carry-over).** Given witnesses, Theorems 1 and 2 of the specification (its Section 13) hold for the split relation and the device rules above, under the assumptions stated there. That is, no value is created, no note is spent twice, only approved spends pass, and unspent notes stay spendable. An approval is read half by half, as in Proposition 12(e), and a note that Theorem 2(e) of the specification calls free may also have its own policy as $\mathrm{sp}$.

The second of those theorems assumes AT, and the first assumes that no asset but the native coin is issued. So the conjecture covers joint payments in the native coin. The specification's format has room for other assets, and swaps would also need a rule that issues one.

### Living with a joint proof

**What it can express.** In a joint part each owner must have a single key, though a threshold signer may stand behind it. Other accounts still need linked parts to spend jointly, so the links that remain on chain would hint at multisignature custody. A part can move one asset beside the native coin. A joint part with $\sigma=\omega=2$ pays only its two owners, with no separate change, and in a swap the owner who receives the native coin must be A.

Neither device's screen names the partner. Whoever opens output $(B,0)$, such as its payee in a solo spend, learns the number of owners from $\mathrm{sp}$. A B that spends nothing must scan the chain to find the part after a restore.

**A malicious partner** needs no funds to learn the ports, which include the asset, the carries and $d_B$. A can waste B's upload at no cost, or hold back a finished transaction until its anchor expires.

**After an abort** the owners can fall back on two linked parts. That takes a second approval, and the first stays valid until it expires. Moreover, $d_B$ is not salted, and A knows all its inputs but B's entries. So A can test the entries that later appear on chain, at one hash chain per guess, and recognize B's spend if they are unchanged. A dummy or checkpoint in B's half blocks this test, since its entry derives from B's fresh salt. But at the last step B sends the entries themselves, still without having seen any proof of A's funds, so an A that aborts after that has them anyway.

**If the anchor expires,** or is lost in a reorganization, both owners must come online to prove again. Owners of linked parts can each prove alone.

**Restoring or copying a disk** is safe for the proof, by Theorem 5(a) and the remark on a stolen seed in Section B.4. But the tag $t_0$ of each draft, B's as well as A's, must stay fresh. A repeat lets anyone match the two drafts, and can raise the fee up to the cap shown (Sections 8 and 10 of the specification).

**If B's masks repeat,** a malicious A gets B's witness. The signature in it covers only this half of this transaction, so A gains no funds. It can, however, prove the transaction again without B until it expires. The witness also holds the nullifier key of each note in B's slots, which all notes at one address share. So A also sees the spend of any other note that it paid to such an address (Sections 3 and 13 of the specification).

**A network observer** sees a distinctive exchange, 47 round trips and 6.6 MB for two inputs, even though the connection is encrypted.

## E. Parameters and costs

We use six shapes, for $\sigma=2$, 4 or 8 input slots at each of two scales. Scale S sizes the ledger's trees for 100 transactions per second, and scale L for 50,000. [A script](../../code/wallets/segmented-hash-proof/shapes.py) searches for thresholds and certificates, and evaluates Theorem 6 exactly.

| $\sigma$, scale | $\nu$ | $n_f$ | $d_0,t_0,g_0$ | $k_1,d_1,t_1,g_1$ | Columns $n$ | $-\log_2\varepsilon$ |
| --- | --- | --- | --- | --- | --- | --- |
| 2, S | 10 | 484 | 12, 49, 17 | 4, 13, 26, 18 | 200,704 | 132.04 |
| 2, L | 10 | 506 | 12, 49, 19 | 4, 13, 26, 19 | 200,704 | 132.36 |
| 4, S | 11 | 616 | 13, 44, 18 | 4, 13, 27, 18 | 360,448 | 132.23 |
| 4, L | 11 | 324 | 13, 44, 20 | 5, 13, 24, 22 | 360,448 | 132.63 |
| 8, S | 11 | 424 | 15, 35, 21 | 5, 13, 25, 21 | 1,146,880 | 132.49 |
| 8, L | 11 | 472 | 15, 36, 19 | 5, 13, 26, 18 | 1,179,648 | 132.16 |

**Soundness.** Every shape has round error $\varepsilon\le 2^{-132}$. In the first, the threshold $A_0$ is 39,427, about a fifth of the columns, so the 49 opened positions give 115 bits and grinding the other 17. The two query rounds set the bound. The folds come next, at 134.2 and 135.1 bits, and every other round has more than 147. At $\varepsilon=2^{-132}$, the random-oracle bound of Theorem 1 reaches 1 near $2^{128.4}$ classical or $2^{64.3}$ quantum queries.

**Hiding.** For one session, the bound $\sqrt{2\kappa}$ of Theorem 2 runs from $2^{-118.7}$ at two inputs to $2^{-117.4}$ at eight. Over $N=2^{40}$ sessions it is at most $2^{-97.4}$. For as many sessions and $Q=2^{128}$ classical queries, the bound $(2Q+nN)N/2^{320}$ of Theorem 3 is $2^{-151}$. Its quantum bound is $2^{-74}$ at $Q=2^{64}$, and reaches 1 near $Q=2^{138}$. With true randomness, A draws 13.1 MB at two inputs, almost all of it for the salts of 64 bytes per column, and up to 75.9 MB at eight.

These bounds are for true randomness, which our times leave out. Drawing 12.9 MB of it takes 1.4 s in Section H of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). Seeded randomness adds $`2\mathrm{Adv}_{\mathrm{prf}}`$, beside $N^2/2^{256}$ per honest role (Theorem 5). Take the bound of Section B.4 at $N=2^{40}$, with $U=2N$ keys. For $2^{128}$ classical queries $`2\mathrm{Adv}_{\mathrm{prf}}`$ is then $2^{-86}$, which exceeds the bounds of both theorems. For $2^{64}$ quantum queries it is $2^{-84}$, which lies between them. [A second script](../../code/wallets/segmented-hash-proof/counts.py) computes these bounds and A's draws.

In the next table, calls and uploads are [counted in the prototype](../../code/wallets/segmented-hash-proof/split.out), with the most outputs allowed, $\omega=32$. The first script computes the mean proof sizes.

| $\sigma$, scale | Calls in the larger half | Room per half | Verifier's calls | Proof, bytes | Of which added by the split | B to A, MB |
| --- | --- | --- | --- | --- | --- | --- |
| 2, S | 935 | 935 | 1,517 | 89,944 | 1,208 | 6.6 |
| 2, L | 976 | 979 | 1,525 | 90,472 | 1,208 | 6.6 |
| 4, S | 1,169 | 1,199 | 1,546 | 90,552 | 1,088 | 11.8 |
| 4, L | 1,251 | 1,263 | 1,534 | 90,072 | 1,088 | 11.8 |
| 8, S | 1,636 | 1,663 | 1,469 | 87,616 | 872 | 37.0 |
| 8, L | 1,800 | 1,855 | 1,528 | 91,160 | 896 | 38.1 |

**What the split adds.** With two inputs and two outputs at scale S, the circuit has $897+896=1{,}793$ calls, against [1,781 unsplit](../../code/systems/registry-specification/leaf_counts.out). The difference is 12 or 13 in all the shapes. A signature check takes 640 calls. An unsplit circuit with only one, and without the two calls for a delegate's certificate, has 1,139, and against that the split costs 654.

An opened column has 64 words instead of 61, and the messages have 4 more, so at equal parameters the proof grows by $8(3t+4)$ bytes. In the first shape that takes it from 88.7 to 89.9 kB.

The verifier makes 1,517 calls instead of 1,516. Its columns cost the same (Section C.6), so the difference is all in the transcript. It saves two calls in round 0 and one in step 2, and spends three more in steps 3 and 4 and one to draw $`\xi_{*}`$. Salting B would add $t+5$ calls and $8(8t+35)$ bytes, or 54 calls and 3.4 kB at two inputs.

**Time.** We [time](../../code/wallets/segmented-hash-proof/times.out) the prototype on one core of a Xeon 8375C, with seeded randomness, and give medians over three series of 21 proofs. With two inputs and two outputs it proves in 0.26 s, including the check before release. Two thirds of that is A's and one third B's. Timed alongside it, the unsplit proof takes 0.24 s, so the split adds 6%. With 32 outputs, a split proof takes 0.40 s at four inputs (0.47 s at scale L) and 1.0 s at eight.

A split proof is merged like any other, as in Section F of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). The merge circuit runs the verifier on each child, and accumulates the two claims about public matrices that are left. For a split child the second claim covers the matrices of both halves, with the weights $`\mathrm{eq}(r''_{*},h)`$, and these have about as many entries as the unsplit circuit's. [Our merge](../../code/wallets/segmented-hash-proof/split/src/merge.rs) of 16 split proofs has 24,356 calls, against 24,342 for unsplit ones, and both take 111 ms per proof. On the same shape and processor, but with merge code of its own and an allocator that keeps freed memory, the specification's [benchmark](../../code/systems/registry-specification/block_bench.out) merges 16 unsplit proofs in 1.21 s, or 75 ms each.

**Network.** B sends $32n$ bytes of digests, 5.4 kB of shares, $24N_0$ bytes for $f^1$ and $224t$ for its opened segments. A sends $\nu+37$ messages, so 47 or 48, which come to about 1.5 kB. At 20 ms per round trip and 20 Mbit/s, we estimate 1 s of latency, plus an upload of 2.6, 4.7 or 15 s for two, four or eight inputs. If an anonymizing network took half a second per round trip, the latency alone would be about 24 s. Agreeing on the transaction beforehand and sending the entries afterward add about three round trips, and each owner approves once.

**On chain.** A joint part is the size of a solo one. By the fields in Section 5 of the specification, a part takes $49+48(\sigma+\omega)$ bytes, and its log $20+8\sigma+65(\omega-1)$. With no payee memo or proof, that is 342, 568 or 680 bytes at $(\sigma,\omega)=(2,2)$, $(2,4)$ or $(4,4)$. Two $(2,2)$ parts with a 32-byte link take 716 bytes and two proofs. They have four slots and four outputs, so the fair comparison is with 680.

**Other routes.** Two accounts on one computer need only the relation of Section D. For owners who distrust each other, we saw that a tree of B's own would cut the upload. Three other routes also cut the round trips, each at some cost.

- A could merge the proofs of two linked parts. That takes 0.53 s in our timings, but the result is visibly joint.
- A's circuit could verify B's proof as a [hidden child proof](../zero-knowledge/hidden-selector-child-proof.md). In Section H of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), the shape for 959 calls, which has room for B's 896, gives 77 kB and is verified in 1,322 calls. So we estimate one message of 77 kB, and $897+1{,}322=2{,}219$ calls in A's circuit before the child's matrix claims are accumulated. This adds a level of recursion. It also takes a larger shape, since the unsplit one for two inputs has [room for 1,871 calls](../../code/systems/registry-specification/leaf_bench.out), and to hide the route all such payments must move to the larger one.
- [The cell design](../systems/cell-design.md) builds every transaction from identical linked cells, so that a link shows nothing special. Its [joint payments](session-memory-joint-payments.md) take three or four flows and survive replay. Each party needs a cell of its own, and the number of cells is visible.

## F. Lean and code

[The Lean files](../../lean/wallets/segmented-hash-proof/README.md) prove the counting lemmas behind the masking argument, in an abstract model and at fixed challenges. There a holder maps blocks of masks to blocks of outputs in finite abelian groups. The triangular form of Lemma 3 is a hypothesis, which the proof of Theorem 7 meets on paper. In the namespace `ShareCounting`, `uniform` and `one_element` are counting forms of Lemmas 3 and 2, `defects` adds up the holders' equations as in the proof of (S) and completeness, and `partition` gives the first two identities of Lemma 6(f). The count in Fact 2 is in [the Lean for correlated agreement](../../lean/short-proofs/johnson-correlated-agreement/). Our shapes' certificates are checked by the scripts, and the other proofs are on paper.

[The prototype](../../code/wallets/segmented-hash-proof/README.md) has both holders, the verifier, the relation of Section D and the merge, with seeded randomness as in Section B.4. Both roles run in one process, and the tests supply the keys, salts and memos in place of devices. So that the tests can run the simulator, its trapdoor target is the hash of a fixed test string instead of zero, and anyone can therefore forge its proofs.

The tests use parts with two slots. They assert that joint and solo payments are accepted, and that tampered messages, altered proofs and witnesses breaking the rules on authority, balance, ports, links, the outflow and checkpoints are all rejected. One test retraces the proof of Theorem 7. It takes the masks of a real half and solves for masks that make a trapdoor half with the same ports send identical shares and openings. Changing one port alters only the share of $e_0$.

## G. Open problems

**Is the ledger private?** Theorem 2(b) compares proofs of one statement, and we do not know that the $w_0$, entries and memos of Section D hide the number of owners. The specification's Theorem 3 treats privacy for the unsplit relation. Our Theorem 4(c) supplies the change of witnesses that its proof needs, with an all-dummy half at $m=0$ under an invented key as the fixed inner witness. But that proof has its own use for the field $\mathrm{sp}$, which would have to be reconciled with B's.

**Can B do without fresh randomness?** Proposition 8 is about this protocol only. Perhaps the finisher could prove that each challenge was properly derived from $n_A$, much as signers prove their nonces in MuSig-DN, by [Nick, Ruffing, Seurin and Wuille](https://eprint.iacr.org/2020/1057).

**Can an abort leave B's later spend unrecognizable?** B must send $d_B$ before proving, since the finisher hashes it into $d$, and we left it unsalted so as to add no bytes on chain. A salt for each half of every part might delay the leak, though only until B sends its entries. The leak would matter more with [static nullifiers](../sets/static-nullifier-exclusion.md), where a note's entry never changes.

**Does extraction work beside honest proofs?** Theorem 5 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) extracts from a classical adversary who is also given honest proofs, whose witnesses the extractor does not see. For the split the question is open, and has a new side. A malicious finisher completes proofs that hold an honest owner's segments, so the extractor can be asked only for the other half. And the sessions that it joins are interleaved and may abort, where that theorem's proof runs each attempt without interruption.

**Can there be more holders?** Section B allows any number, but the layout of Section C has no room for four. With 13 rows each and $\nu=9$, steps 3 and 4 would take 11 and 24 pads in place of 5 and 12. The total is $63+34+11+24+28+1+12=173$, against the 159 positions of $I_p$. Section B also assumes that a share reads only its holder's witness, its randomness and the challenges. A split whose shares read received values needs new proofs.

**What else can it be combined with?** A verifier that wants a stronger check could open more columns, but the masks limit $t$ to 63, so at $t=49$ there is room for 14 more. And where wallets all share one recent anchor, a slow session's older anchor would hint that the payment is joint.

## H. Related work

[Ozdemir and Boneh](https://eprint.iacr.org/2021/1530) build collaborative proofs over a secret-shared witness, and for hash-based proofs suggest a Merkle tree per prover. [Pappas, Papadopoulos and Papamanthou](https://eprint.iacr.org/2026/729) give each prover a subtree (Section 4), show that this preserves round-by-round soundness against quantum attackers, and spread the work with tensor codes. Closest to our format are the threshold signatures of [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125), whose signers share one tree (Section 6). The authors first consider putting the digests of the signers' shares side by side, which means opening every share. To shorten the openings, they instead hash a masked sum of the shares, together with a digest of the seed of each signer's mask. They use an arithmetic black box for products. We need no joint multiplication, because our protocol keeps every product of secrets inside one half, and only linear constraints cross.

[Dayama et al.](https://eprint.iacr.org/2021/1599) consider spends from several wallets, as we do. They use homomorphic commitments, prove privacy against semi-honest provers, and pay according to the part of the circuit that the provers share. [Alghazwi, Bontekoe, Visscher and Turkmen](https://eprint.iacr.org/2024/1209) and [Garg, Goel, Kolonelos and Sinha](https://eprint.iacr.org/2025/1147) link the parts of a witness by commit-and-prove, and [Aldema Tshuva et al.](https://eprint.iacr.org/2026/410) let distrusting parties update a proof step by step. In these notes, [batch proofs across wallets](../recursion/shared-challenge-batch-proofs.md) share challenges among independent statements.

Our verifier repeats some calls of every holder, and [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) show that such a cost is hard to avoid. Suppose that $k$ parties share a witness and compute a straight-line extractable proof, with no reference string, whose prover makes at least $k$ queries. Suppose also that they use the random oracle as a black box, and that a query and the statement tell which party first made it. By their Theorem 3.20, hiding the witness from $k-1$ parties then takes at least $k$ queries by the verifier. [Carozza and Couteau](https://eprint.iacr.org/2024/1897) study that cost for threshold signatures.

[Garg et al.](https://eprint.iacr.org/2025/1026) show that a collaborative proof of an invalid witness can leak an honest prover's input. Lemma 2 assumes nothing about the partner's witness, so here such an attack reads only the defect from the shares. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) derive a single prover's randomness from a PRF of its witness, the approach that Section B.4 adapts to two holders.

Lemmas 1, 3 and 4 follow Lemma 1, the proof of Theorem F.2 and Lemma B.3 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). Its Appendix C sketches extraction through a masked inner digest, as in the [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment (see Definition 19 of [Unruh](https://eprint.iacr.org/2015/361)), and Theorem 1 proves it for our format. Lemma 5 follows Lemmas 7 and 8 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), which draw on [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), on [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), and on [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166).
