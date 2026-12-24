# Unlinkable re-proofs for any hash

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, proofs are built from other proofs. A proof that is *released*, or handed to strangers, should be [unlinkable to the proofs it was built from](../../goals.md#r18), even for the people who made them, and that [privacy should hold retroactively](../../goals.md#r19). With curves, random masks fold into a proof linearly. With hashes, the natural way to rerandomize is to prove again. A *re-proof* is a proof whose witness holds other proofs, its *children*.

A hash-based proof is usually shown to hide its witness by programming a random oracle. But the circuit of a re-proof verifies its children, so it computes the hash, and a hash that a circuit computes cannot be programmed. Can we prove hiding while assuming nothing about the hash?

We can. The idea is to hash each Merkle leaf $u$ as $(u+Ts,s)$, where $s$ is a salt longer than the digest and $T$ is a fresh public random matrix. This turns an interactive oracle proof (IOP) that hides perfectly into a proof that is statistically *witness indistinguishable* (WI): it shows almost nothing about which witness of its statement the prover used. The children of a re-proof are part of its witness, so for re-proofs WI is unlinkability.

**Main theorem (Theorems 3 and 10).** Take an IOP whose messages and openings have the same distribution for every witness, at each vector of challenges outside a public bad set. The prover aborts on that set, and otherwise only on public tests. Compile the IOP as in Section 2, with $N$ leaves, $\ell$-bit salts and $\sigma$-bit digests, and let a proof take at most $R$ attempts, each on true (uniform) randomness. Then for all hash functions, an adversary who is shown $Q$ proofs tells two witnesses apart with advantage at most

```math
\sqrt{2QRN\cdot 2^{\sigma-\ell}}.
```

A re-proof hashes one more leaf, with a salt of the same length. With $N+1$ for $N$, the same bound holds for re-proofs of one statement from any two inputs that pass the checks of Section 5, if the circuit meets the structural condition (S) given there. The children may be of any depth, and may even be forged.

The adversary is unbounded, so it may be quantum, though its requests and the proofs that it receives are classical. Our prototype (Section 7) has $\sigma=256$, $\ell=576$, $N=56\cdot 2^{12}$ and $R=4$. At these sizes, with independent salts, [we compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) a bound below $2^{-149.5}$ for one proof, and below $2^{-129.5}$ for $2^{40}$ proofs.

Statistically hiding leaves are a known method, and Section 8 gives its sources. We give a form of it in which one key $T$ serves a whole Merkle tree, and show that the bound is nearly tight, even for random hashes (Theorem 5). Its main price is randomness, 17 MB per attempt at our sizes. A generator shaped like the Merkle tree cuts that to 0.7 MB, and costs one bit of the bound (Theorem 6). With that generator and a toy application, the prototype [merges two checked children](../../code/zero-knowledge/unlinkable-reproofs/prototype/bench.out) into a re-proof of 109 kB in 0.57 s. Its bound leaves almost no room for a flaw in the random source (Section 7).

WI hides nothing that the statement shows. Hiding which note was spent takes two more things: zero knowledge, which Theorem 12 adds in a non-uniform form, and a hypothesis that the statements themselves hide the note. Condition (S) is proved for a simple recursive circuit (Section 6), and tested on the prototype. And only hiding is free of assumptions on the hash. The compiler preserves soundness for one layer, with the hash modeled as a random oracle (Proposition 4), and we do not prove soundness under recursion.

## 1. The idea

A compiled proof shows two kinds of data. The messages and opened leaves of the IOP are masked by the IOP itself. The digests of unopened leaves, and of the tree nodes above them, are not, and they are our concern.

**A digest that cannot leak.** The usual defense is to hash each leaf $u$ with a random salt, as $(u,s)$. Now take a hash whose digest begins with the first bit of its input. It may well be collision resistant, yet it shows a bit of $u$ however long the salt is.

Give the same hash $(u+Ts,s)$ instead. It now shows a bit of $u+Ts$, which the salt masks. A hash that knew $T$ could subtract $Ts$ again, but the hash is fixed before $T$ is drawn, and does not read it. The verifier does know $T$, so it can recover $u$ when the leaf is opened.

The same thing happens for every hash. As $s$ varies, the pair $(u+Ts,s)$ runs over a coset of the subspace of pairs $(Ts,s)$, so we call it a *coset leaf*. Think of the hash as sorting its inputs into $2^{\sigma}$ bins, one for each digest. The coset is a sample of $2^{\ell}$ inputs, and when $T$ and $u$ are random its points are pairwise independent. A sample that is far larger than the number of bins falls into them in almost the same proportions as the whole space does. So the digest has nearly the same distribution for nearly every $u$ (Lemma 2). To keep the leaves from landing on the few exceptions, the prover first adds a public random *shift* to them.

**Fiat–Shamir is one more verifier.** Once the digests say nothing about the leaves, they might as well be random values that the verifier chose. The Fiat–Shamir hash is then a verifier that picks each challenge as some function of the messages so far. Since we assume nothing about it, it may be a malicious one. But if two witnesses give exactly the same distribution of messages at each fixed sequence of challenges, no way of choosing the challenges can separate them (Lemma 1).

**From one proof to re-proofs.** WI compares valid witnesses of one statement, and a re-proof has to earn both halves of that. Every child that we accept must lead to a valid witness, or its maker could mark it by making the re-proof fail. And the statement must not give the children away. A recursive circuit leaves part of each child's verification to the final verifier, as a claim that joins its own statement, so that claim must not depend visibly on the children. Section 5 arranges the first by testing each child with the circuit's own constraints, and the second with a random pad that is hashed as one more coset leaf.

## 2. Model

All sets are finite. We write $\mathrm{SD}$ for statistical distance and $\mathrm{KL}$ for relative entropy in nats. The chi-squared divergence is $\chi^2(P\Vert P')=\sum_d(P(d)-P'(d))^2/P'(d)$, summed over the support of $P'$, and $\mathrm{KL}\le\chi^2$ when $P$ lies inside that support. We use the chain rule, convexity and data processing for $\mathrm{KL}$, and Pinsker's inequality $\mathrm{SD}\le\sqrt{\mathrm{KL}/2}$. An adversary's *advantage* is the difference between its probabilities of output 1 for the two values of a hidden bit $b$.

### The IOP

Let $\mathcal{R}$ be a relation, $\mathbb{K}$ a finite field and $A=\mathbb{K}^a$ the set of leaf values. The prover has $(x,w)\in\mathcal{R}$ and randomness $r$, which we call its *masks*. In round $i\le n$ it sends a *clear* message $m_i$, and leaves $f[j]\in A$ for $j\in J_i$. The leaves are *sealed*: the verifier sees only those that are later opened. The message and the leaves are functions of $`(x,w,r,c_{<i})`$, and after sending them the prover receives a challenge $c_i$. The index sets $J_i$ are fixed and disjoint, with $N$ elements in all.

Openings are part of the clear messages. Public functions of $`(x,m_{\le i},c_{<i})`$ give the set $`O_i\subseteq J_{\le i}`$ of leaves opened so far, and their values, which equal $f[j]$ whatever the challenges are.

A *view* is a pair $v=(m,c)$ of all clear messages and all challenges. We say that the prover is *fed* $c$ if it is run with that vector of challenges fixed in advance. Let $p_w(v)$ be the probability that the prover with witness $w$, fed $c$, sends $m$. Our one hypothesis on the IOP is perfect witness indistinguishability on a public set of *good* views.

- **(PWI)** There is a predicate $\mathrm{Good}(x,v)$ such that $`p_w(v)=p_{w'}(v)`$ for all good $v$ and all witnesses $w,w'$ of $x$.

Perfect honest-verifier zero knowledge with uniform challenges gives (PWI) with every view good. A statistical error, however small, must be cut out by $\mathrm{Good}$. For example, let $m_1$ be a long uniform string, and let the prover send $m_2=w$ if $c_1=m_1$. An honest verifier almost never learns $w$, but the verifier that answers $c_1=m_1$ always does, and an arbitrary hash may be that verifier. So the views with $c_1=m_1$ must be called bad, and the compiled prover will discard them. To be useful, $\mathrm{Good}$ must be cheap to test and likely to hold.

### Keys

Salts lie in $V=\mathbb{K}^e$ and digests in $\Sigma$. Put $|V|=2^{\ell}$, $|\Sigma|=2^{\sigma}$ and

```math
\delta=2^{\sigma-\ell}.
```

A *key* is a random linear map $T:V\to A$. It is *universal* if $Ts$ is uniform for each $s\ne 0$. A short universal key is the Hankel matrix $`T_{ii'}=\theta_{i+i'}`$, for a uniform $\theta\in\mathbb{K}^{a+e-1}$. Indeed, if $`s_{i^{*}}`$ is the last non-zero entry of $s$, then $`(Ts)_i`$ is $`\theta_{i+i^{*}}s_{i^{*}}`$ plus terms in earlier entries of $\theta$, so each entry of $Ts$ is uniform given those before it.

### The compiler

Fix arbitrary total functions: leaf hashes $`h_{x,j}:A\times V\to\Sigma`$, challenge functions $H_i$, and an output function $\mathrm{Out}$, which may return $\bot$. An *attempt* begins by making its *draws*, all independent: a universal key $T$, masks $r$, a uniform shift $k_i\in A$ for each round and a uniform salt $s_j$ for each leaf. In round $i$ it shifts and hashes each leaf $j\in J_i$, and then derives the challenge:

```math
u_j=f[j]+k_i,\qquad d_j=h_{x,j}(u_j+Ts_j,s_j),\qquad c_i=H_i(x,T,k_{\le i},m_{\le i},d_{J_{\le i}},s_{O_i}).
```

The attempt's *record* is everything that a proof could be made from. It is $`(T,k,d,v,s_{O_n})`$ if the view $v$ is good, and $(T,k,d,\bot)$ if not, where $d$ lists all $N$ digests. Its *result* is $\mathrm{Out}(x,\text{record})$ if $v$ is good, and $\bot$ if not. $\mathrm{Prove}(x,w)$ repeats attempts until a result is not $\bot$, and outputs that result, or $\bot$ if it reaches a cap on attempts. $R$ is the cap, or any bound on the expected number of attempts that holds for every input.

Merkle paths, transcript hashes, size caps and a final verification are all parts of $H_i$ and $\mathrm{Out}$. So is *grinding*, a search for a nonce that serves as a proof of work before a challenge, if the prover takes the least nonce that works. The usual BCS compiler, of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), is therefore covered when it uses these leaves, under three conditions:

1. The leaf hashes read neither $T$, nor a shift, nor the transcript.
2. The prover has no other reason to abort.
3. All provers use the same functions. Two provers that search for a nonce in different orders can be told apart.

**Game WI.** The adversary knows all the functions. Up to $Q$ times, adaptively, it submits $(x,w^0,w^1)$ with both pairs in $\mathcal{R}$, and receives $\mathrm{Prove}(x,w^b)$. The game promises nothing for an invalid witness, and the prover's running time is outside it.

## 3. One proof

The first lemma says that choosing challenges adaptively gains nothing. A verifier can decide which views are possible, but it cannot change the probability of a possible view.

**Lemma 1 (freezing).** Let a verifier answer $`c_i=C_i(m_{\le i})`$, and put $`C(m)=(C_i(m_{\le i}))_i`$.

- (a) Masks $r$ give the view $(m,c)$ if and only if $c=C(m)$ and the prover fed $c$ sends $m$.
- (b) Let $C$ also read randomness $r'$ that is independent of $r$. Under (PWI), the joint distribution of $r'$ and of ($v$ if it is good, and $\bot$ otherwise) is the same for all witnesses of $x$.

*Proof.* (a) Induct on the rounds. If the first $i-1$ agree with $(m,c)$, then the prover has seen $`c_{<i}`$, and it sends what it sends when fed $c$. (b) Fix $r'$. By (a), a view has probability $p_w(v)$ if $c=C(m)$, and 0 if not. For a good $v$ this does not depend on $w$, and $\bot$ has the remaining mass. ∎

The second lemma is the sampling argument of Section 1. We state it for any distribution of salts, since Section 4 will use it for weak random sources.

**Lemma 2 (coset leaf).** Let $h:A\times V\to\Sigma$ be any function and $\varpi$ a distribution on $V$. Let $`P_{T,u}`$ be the distribution of $h(u+Ts,s)$ for $s\sim\varpi$, and $P$ that of $h(u',s)$ for an independent uniform $u'$. For a universal $T$ and an independent uniform $u$, the mean of $`P_{T,u}`$ is $P$, and

```math
\mathbb{E}\,\chi^2(P_{T,u}\Vert P)\le|\Sigma|\max\varpi.
```

For uniform salts the right side is $\delta$.

*Proof.* Fix a digest $d$, and let $X_s$ be the indicator of $h(u+Ts,s)=d$. These indicators are pairwise independent, since $(u+Ts,u+Ts')$ is uniform on $A^2$ for $s\ne s'$. So $`P_{T,u}(d)=\sum_s\varpi(s)X_s`$ has mean $P(d)$ and variance at most $`\sum_s\varpi(s)^2\,\mathbb{E}X_s\le P(d)\max\varpi`$. Divide by $P(d)$ and sum over $d$. ∎

Each leaf therefore costs at most $\delta$ in relative entropy. We add these costs over all leaves, attempts and proofs, and convert to statistical distance only at the end. That is why $N$, $R$ and $Q$ stand under the square root.

**Theorem 3 (WI for every hash).** Assume (PWI). For all $h$, $H$ and $\mathrm{Out}$:

- (a) Each true statement $x$ has a distribution $\mathcal{D}(x)$ with $\mathrm{KL}(\mathrm{Prove}(x,w)\Vert\mathcal{D}(x))\le RN\delta$ for every witness $w$.
- (b) The advantage in Game WI is at most $\varepsilon=\sqrt{2QRN\delta}$, even if the records of all attempts are shown.
- (c) Let the leaf hashes not read $x$, and let $R$ be the cap. Then one public universal $T$, drawn independently of $h$, may serve all proofs, and (b) holds in the mean over $T$.

*Proof.* Write $P_j$ and $`P_{j,T,u}`$ for the distributions of Lemma 2 for $`h_{x,j}`$, and put $`\delta_j(T)=\mathbb{E}_u\,\chi^2(P_{j,T,u}\Vert P_j)`$. Drawing $s_j$ and hashing is the same as drawing the digest first, as $`d_j\sim P_{j,T,u_j}`$, and then drawing $s_j$ uniformly among the salts that give it. The *ideal* attempt draws $d_j\sim P_j$ instead, which ignores the leaf. It draws $s_j$ by the same rule, or uniformly from $V$ if no salt fits.

*The real attempt is close to the ideal one.* Fix $T$. Both attempts generate $r$, and then $k_i$, $d_j$ and $s_j$ round by round, with the same conditional distributions except for $d_j$. By the chain rule their divergence is $`\sum_j\mathbb{E}\,\mathrm{KL}(P_{j,T,u_j}\Vert P_j)`$, with the mean taken over the real attempt. For $j\in J_i$, the leaf $f[j]$ is a function of values drawn before $k_i$, so each $u_j$ on its own is uniform. The divergence is therefore at most $\sum_j\delta_j(T)$, whose mean over $T$ is at most $N\delta$.

*The ideal record does not depend on $w$.* In the ideal attempt, $(T,k,d)$ is independent of $r$. Write the rule for $s_j$ as a function of $(T,u_j,d_j)$ and a fresh random value. For an opened leaf $u_j$ is public, so a verifier could apply this rule itself. The challenges thus come from a verifier whose randomness $r'$ consists of $T$, $k$, $d$ and the fresh values. The record is a function of $r'$ and of ($v$ or $\bot$), and Lemma 1(b) applies.

*Attempts and requests.* Let $\mathcal{D}(x)$ run ideal attempts under the same stopping rule. An attempt adds at most $N\delta$ times the probability that it runs, which gives (a). Given the classical history, the adversary's next request has the same distribution whoever answers. So for each $b$, the game's transcript has divergence at most $QRN\delta$ from the one answered by $\mathcal{D}$. Pinsker's inequality, once for each $b$, gives $2\sqrt{QRN\delta/2}$, which is (b). For (c), count $T$ as part of the transcript. Given $T$, each attempt adds at most $\sum_j\delta_j(T)$, whatever was requested. ∎

The theorem promises hiding for every hash, but not completeness. Under some $H$ every attempt may abort, as it does when $c_1=m_1$ in the example of Section 2.

The shift is there only to make $u_j$ uniform given $T$, so leaves that are sent in the first round and are already uniform need none. Other leaves can leak without it. Take $a=e=1$, let $h(u',s)$ output a bit of $u'/s$ when $s\ne 0$, and seal either 0 or 1. For every $s\ne 0$, sealing 0 gives a bit of $T$, while sealing 1 gives a bit of $T+1/s$, which varies with the salt.

The proof allows two small extensions. A leaf hash may read a public nonce, drawn from a fixed distribution and independently of all other draws, since we can fix the nonce first. And the salts need not be uniform: it is enough that they are independent, with one distribution that depends on neither $T$ nor $w$. The rule for $s_j$ then samples from that distribution given $d_j$, and the bounds hold with its min-entropy in place of $\ell$.

### Soundness of one layer

Coset leaves cost nothing in soundness, because they are only a public encoding of the leaves. We say that an IOP has *round-by-round knowledge errors* $\varrho_i$ if two things hold. Each prefix that ends in the $i$-th prover move has a set of bad challenges of density at most $\varrho_i$. And an efficient extractor maps every accepted transcript without a bad challenge, leaves included, to a witness.

**Proposition 4 (soundness transfer).** Let the encoded IOP send $T$ with $m_1$, $k_i$ with $m_i$, and leaves in $A\times V$, and let it run the original verifier on the leaves decoded by $(u',s)\mapsto u'-Ts-k_i$. It has the same errors and the same query count as the original. So the random-oracle theorems for BCS with unsalted trees apply to one layer unchanged.

*Proof.* $T$ and $k_i$ are fixed before $c_i$. So for any $T$ and $k$, honest or not, decoding maps prefixes to prefixes, and decoding a longer prefix extends the decoding of a shorter one. Pull back the bad sets and the extractor along this map. The same works for a state function, in the sense of Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). ∎

### The bound is nearly tight

A 576-bit salt for a 256-bit digest may look like the price of allowing every hash. But against an unbounded adversary, a random hash can need almost as much.

Suppose that the adversary knows the two values that an unopened leaf might hold. For each, it counts the salts that would explain the digest. Both counts are near $1/\delta$, but the true value has one extra salt, the one that the prover used. A gap of 1 against noise of about $\sqrt{1/\delta}$ gives an advantage of about $\sqrt{\delta}$, and adding up the counts over many leaves multiplies it by the square root of their number.

**Theorem 5 (tightness).** Let the $`h_{x,j}`$ be independent uniform functions, the $H_i$ constant, every view good and no result $\bot$. Let the result show $T$, $k$, $v$ and the digests of $N'$ unopened leaves at fixed positions, whose values $f^b[j]$ are determined by $(v,w^b)$ and differ for $b=0,1$. On average over $h$, the best advantage of an unbounded adversary is at least:

- (a) $\frac{1}{4}\sqrt{QN'\delta}$ over $Q$ distinct such statements, if $QN'\delta\le 1$ and $\sigma\ge 4$;
- (b) $1-(1-(1-2^{-\sigma})^{|V|})^{N'}$;
- (c) $1-2^{\ell_1-N'\sigma}$, if all draws are a function of $\ell_1$ bits, and that function is independent of the hashes.

With independent uniform node hashes, (c) also holds for $N'$ fixed disjoint subtrees of height below $i_1$, each of which holds such a leaf and shows its root, with $\sigma-\log_2i_1$ in place of $\sigma$.

*Proof.* Let $`B_{j,b}`$ count the salts that give $d_j$ from $f^b[j]$, and put $p_0=2^{-\sigma}$. The inputs counted for $b=0$ and $b=1$ are disjoint, and $(T,k,v)$ is independent of $h$. So when the hidden bit is $b$, the counts are independent, with $`B_{j,b}\sim 1+\mathrm{Bin}(|V|-1,p_0)`$ and $`B_{j,1-b}\sim\mathrm{Bin}(|V|,p_0)`$.

(a) Put $N''=QN'$, and test whether $`\sum_j(B_{j,0}-B_{j,1})`$ is positive. Splitting one trial off each $`B_{j,1-b}`$ writes this sum as $Z+Y$ when $b=0$ and as $Z-Y$ when $b=1$. Here the signal $Y\sim\mathrm{Bin}(N'',1-p_0)$ is independent of the noise $Z$, which is a difference of two independent copies of $\mathrm{Bin}(N''(|V|-1),p_0)$. The advantage is $`\Pr[-Y<Z\le Y]`$. By symmetry it equals $`\mathbb{E}\,\Psi(Y)`$, where $\Psi$ is the distribution function of $|Z'|$ and $Z'$ is $Z$ plus uniform noise on $[-\frac{1}{2},\frac{1}{2}]$.

Now $Z$ is a sum of independent symmetric steps $-1,0,1$, with 0 the most likely. Each such step keeps a distribution symmetric and non-increasing away from 0, so $\Psi$ is concave. With $`\varsigma^2=\mathrm{Var}\,Z'`$, Chebyshev's inequality gives $\Psi(\sqrt{3}\varsigma)\ge\frac{2}{3}$. The hypothesis $N''\delta\le 1$ gives $Y\le N''\le\sqrt{3}\varsigma$, so by concavity $\Psi(Y)\ge 2Y/(3\sqrt{3}\varsigma)$. Inserting $\mathbb{E}Y$ and $\varsigma^2\le(N''/\delta)(2-2p_0+\frac{1}{12})$ gives at least $0.257\sqrt{N''\delta}$.

(b) Test whether some $`B_{j,1}`$ is 0. That never happens when $b=1$, and has the stated probability when $b=0$.

(c) Test whether some string of $\ell_1$ bits gives the shown values under $w^1$. When $b=1$, one does. When $b=0$, a string that gives the same $T$, $k$ and $v$ hashes a different input at each of the $N'$ leaves. It must therefore collide at each leaf, or at one of $i_1$ levels in each subtree. Take a union bound over the strings. ∎

An IOP that seals $w$ in every leaf and opens none has $N'=N$, if the result shows every digest. So at $R=1$, and in the range of (a), no bound for all hashes and IOPs improves on $\varepsilon$ by more than a factor $4\sqrt{2}$, or 2.5 bits.

A real proof shows fewer leaf digests. Suppose that 56 fixed Merkle paths each show one such leaf. [We compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that the gap is then 8.5 bits at our $N$. An advantage of $2^{-128}$ at $Q=2^{40}$ and $R=1$ needs salts of at least 554 bits, and 571 suffice. With a salt only as long as the digest, an adversary with unlimited computation has advantage at least $1-2^{-37}$. All three tests are exhaustive searches, so they say nothing about bounded adversaries. Nor need the theorem apply to our prototype, whose spare masks may leave an unopened leaf undetermined. Whether its IOP needs long salts under a random hash is open.

## 4. The prover's randomness

An attempt spends $N\ell$ bits of true randomness on salts. In the prototype, which seals leaves in one round, that is 16.5 MB of the 17.0 MB that it would draw in all.

The usual answer is seeded randomness, which expands a short fresh seed with a pseudorandom generator. That gives a computational bound, $`\varepsilon+2Q\,\mathrm{Adv}_{\mathrm{prg}}`$ (Proposition C.3). It gives no protection if the prover is cloned, since a repeated seed repeats every draw. Where Theorem 5(c) applies, statistical hiding needs a seed about as long as the digests that the proof shows, which is 21 kB for 56 disjoint paths of length 12. So the seed cannot be tiny, but it can be far shorter than the salts.

### The tree generator

Most leaves are never seen, even as digests. They affect the proof only through the digest of some ancestor, and one short digest can be fooled by salts that are far from independent.

Take two sibling leaves, and give them the salts $s$ and $`k^{*}+T^{*}s`$, for a universal $`T^{*}`$ and a uniform $`k^{*}`$. Their parent's digest is some function of $`(k^{*}+T^{*}s,s)`$, and that pair is a coset leaf. By Lemma 2, the digest is distributed almost as if the two salts had been independent. We can repeat this at every height, with one $`(T^{*},k^{*})`$ per height, so that a single *label* at the top of a subtree supplies all its salts. This is [Nisan](https://doi.org/10.1007/bf01305237)'s generator, laid along the Merkle tree.

It is not yet enough, because a proof also opens some leaves, and shows their salts and the digests beside their paths. But with $t$ openings in trees of arity $\nu$, at most $\nu t$ nodes of each height are involved. So we add a $\nu t$-wise independent value to every label. Any fixed choice of those nodes then has fresh labels.

**The trees.** Let the leaves of one round lie under at most $\nu t$ trees of arity $\nu\ge 2$ and height $i_0$. A node's digest is any function of its children's digests. The *root*, also in $\Sigma$, is any function of the digests at height $i_0$. At most $t$ leaves are opened.

For a set $J$ of leaves, the *path nodes* are $J$ and its ancestors. The *side nodes* are the other children of path nodes, and the other nodes at height $i_0$. The *shown data* are the salts of $J$ and the digests of the side nodes. We require that challenges read the trees only through the root until all opened positions in them are fixed, and that later challenges and the result read them only through the shown data.

**The generator.** Labels lie in $`V^{*}=\mathbb{K}^{e^{*}}`$, with $`e^{*}\ge e`$ and $`|V^{*}|=2^{\ell^{*}}`$. The generator's seed is secret and truly random, and it has two parts.

- For each height $i\le i_0$, a *pool* gives each node of that height a value in $`V^{*}`$, and these values are uniform and $\nu t$-wise independent. If $|\mathbb{K}|\ge N$, the values of a random polynomial of degree below $\nu t$ will do.
- For each height $i\ge 1$, a *key* consists of a universal $`T_i^{*}:V^{*}\to(V^{*})^{\nu-1}`$ and a uniform $`k_i^{*}`$.

The nodes at height $i_0$ take their pool values as labels. A node at height $i$ with label $s$ gives its $\nu$ children the labels $`(s,k_i^{*}+T_i^{*}s)`$, plus their own pool values. A leaf's salt is the first $e$ entries of its label.

**Theorem 6 (tree generator).** For all such functions, the distribution of an attempt's result under the generator has $`\mathrm{KL}\le 2^{2\sigma-\ell^{*}}N`$ from its distribution under independent salts. With cap $R$, and with only results shown, the advantage in Game WI grows by at most

```math
\sqrt{2QRN\cdot 2^{2\sigma-\ell^{*}}}.
```

If several rounds use the generator, each adds its own term to the advantage.

*Proof.* Fix all other draws, and hence the leaf values. Put $`\delta^{*}=2^{\sigma-\ell^{*}}`$.

*One subtree.* Fix a node of height $i$ and the pools below it. Let $P$ be the distribution of its digest for a uniform label, given the keys, and let $`P^{*}`$ be the distribution under independent salts. We claim that $`\mathbb{E}\,\mathrm{KL}(P\Vert P^{*})`$, the mean over the keys, is at most $`\delta^{*}`$ times the number of inner nodes of the subtree.

Given the lower keys, the digest is a function of $`(k_i^{*}+T_i^{*}s,s)`$. By Lemma 2, the mean $P'$ of $P$ over key $i$ is the digest's distribution when the children have independent uniform labels, and $`\mathbb{E}\,\mathrm{KL}(P\Vert P')\le\delta^{*}`$. Because $P'$ is the mean,

```math
\mathbb{E}\,\mathrm{KL}(P\Vert P^{*})=\mathbb{E}\,\mathrm{KL}(P\Vert P')+\mathrm{KL}(P'\Vert P^{*}).
```

The last term is at most the sum of the children's divergences, and the claim follows by induction.

*A fixed set of openings.* Fix $J$. Reveal the keys and all pool values at path nodes. This fixes the salts of $J$, which are independent and uniform. Then for $i=0,\ldots,i_0$, reveal first the digests of the side nodes at height $i$, and then pool $i$. At most $\nu t$ path and side nodes share a height, and what was revealed earlier reads pool $i$ at path nodes only. So given the past, these side nodes have independent uniform labels.

Compare this with the process that draws their digests from the distributions $`P^{*}`$, and keeps every other conditional distribution. Its shown data have the distribution $`P_J^{*}`$ that independent salts give. Keys and pools are independent and the subtrees of side nodes are disjoint. So by the claim, the generator's distribution $P_J$ of shown data has $`\mathrm{KL}(P_J\Vert P_J^{*})\le N\delta^{*}`$.

*Openings that depend on the root.* The opened set is a function $J(d)$ of the root $d$, and the shown data determine the root. So the two distributions of (root, shown data) agree with $`P_{J(d)}`$ and $`P_{J(d)}^{*}`$ on data whose root is $d$. A divergence is a sum of non-negative terms $`p\ln(p/p^{*})-p+p^{*}`$, so theirs is at most

```math
\sum_d\mathrm{KL}(P_{J(d)}\Vert P_{J(d)}^{*})\le 2^{\sigma}N\delta^{*}.
```

For the game, use the chain rule over attempts and Pinsker's inequality for each $b$. With several rounds, replace their salts one round at a time. ∎

The last step costs a factor $2^{\sigma}$, so we make labels one digest longer than salts, with $`\ell^{*}=\ell+\sigma=832`$. The new term then equals $\varepsilon$, and the whole bound is $2\varepsilon$. For our leaves and $t=56$, a fresh seed takes 143 kB with binary trees ($\nu=2$, $i_0=11$), or 191 kB with the prototype's ($\nu=8$, $i_0=3$), in place of 16.5 MB of salts ([our figures](../../code/zero-knowledge/unlinkable-reproofs/figures.py)). The other draws add 0.5 MB. The verifier is unchanged, and the prover stores nothing between proofs.

### Weak sources

So far the draws have been exactly uniform. Lemma 2 helps once more if the source only has high min-entropy. A whole attempt is a function from long draws to a short result, so we can treat it as the hash.

**Proposition 7 (weak sources).** Let an attempt map uniform draws in a vector space over $\mathbb{K}$, and one of $2^{\ell_2}$ inputs, to one of $2^{\ell_3}$ results. Publish once a universal $T^{\circ}$ and a uniform $k^{\circ}$, independent of all the functions. Let each attempt take $k^{\circ}+T^{\circ}s$ as its draws, with an independent $s$ from a distribution of min-entropy $\ell_4$ that was fixed beforehand. Then the game bound of Theorem 6 holds with $2^{\ell_2+\ell_3-\ell_4}$ in place of $`2^{2\sigma-\ell^{*}}N`$.

*Proof.* For each input, apply Lemma 2 to the map from draws to results. The sum of $\chi^2$ over all inputs has mean at most $2^{\ell_2+\ell_3-\ell_4}$. Given $(T^{\circ},k^{\circ})$, that sum bounds the divergence of every attempt. ∎

At the prototype's sizes, an input takes 225 kB and a result 112 kB. [We compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that a source whose min-entropy is 304 bits more than their sum, about 337 kB, would add $2^{-150.5}\sqrt{Q}$ to the advantage. With a Hankel key and the tree generator, the public pair takes twice the 0.7 MB of draws, plus the length of $s$. That is 1.7 MB for a uniform $s$, and more for a weaker source.

The pair itself must be uniform, so an adversary must not choose it, and it cannot be expanded from a short seed. Whatever is chosen after it counts as input. Some uniform randomness is hard to do without: [Bosley and Dodis](https://eprint.iacr.org/2006/283) and [Dodis and Yao](https://eprint.iacr.org/2014/623) show limits on the privacy that imperfect sources can give.

### Clones

A prover that is restored from a backup, or cloned, may repeat its draws. A mask that is used under two challenges then cancels: from $r+cw$ and $r+c'w$, anyone can compute $w$.

The usual cure derives the draws from the input under a secret key, but that gives up statistical hiding. We want both. The prover should mix a keyed function $F_K$ of its input with a *tape* $\tau$ from its random source, so that the draws are exactly uniform when the tape is, and still look fresh when it is not. One call to $F_K$ does not suffice in either obvious form. With $\tau+F_K(\mathrm{in})$, two tapes that differ in one salt repeat all the masks, under new challenges. And $\tau+F_K(\mathrm{in},\tau)$ need not be uniform. Two calls, arranged as in a Feistel network, do suffice.

Let $\mathrm{in}$ be all that an attempt reads besides its draws: the parameters, the circuit, an identifier of the prover's code, $x$, $w$ and the number of the attempt. The attempt must be a function of $\mathrm{in}$ and the draws, so no parallel search may race for a nonce. Let the draws form an element of a group. The tape is $\tau=(\tau_0,\tau_1)$, where $\tau_0$ has $\ell_0$ bits and $\tau_1$ is such an element, and $F_K(1,\cdot)$ and $F_K(2,\cdot)$ have these two ranges. A *hedged* attempt takes as its draws

```math
\tau_1+F_K\big(2,\mathrm{in},\tau_0\oplus F_K(1,\mathrm{in},\tau_1)\big).
```

**Theorem 8 (hedged attempts).**

- (a) If each tape is uniform given $K$, $\mathrm{in}$ and the past, then so are the draws, for every $F$. So all the bounds above hold, even if $K$ is known.
- (b) Let $K$ be uniform, shared by all clones and used nowhere else. Let the adversary supply the tapes, subject to the rule that two attempts have equal $(\mathrm{in},\tau)$ for $b=0$ exactly when they do for $b=1$. With cap $R$, the advantage is at most $`\varepsilon+2\,\mathrm{Adv}_{\mathrm{prf}}+2^{-\ell_0}RQ^2`$, where $`\mathrm{Adv}_{\mathrm{prf}}`$ is the advantage against $F$, as a pseudorandom function, of a distinguisher that runs the game. With the tree generator, Theorem 6 adds its term.

*Proof.* (a) The last argument of the outer call is uniform and independent of $\tau_1$, so $\tau_1$ masks that call's output.

(b) Replace $F_K$ by a random function. Then answer the outer call with a fresh value for each new pair $(\mathrm{in},\tau)$. This second change matters only if two distinct pairs give the same outer arguments. Such pairs need the same attempt number and different $\tau_1$. They then collide with probability at most $2^{-\ell_0}$, since the answers no longer depend on the inner calls. Now new pairs have uniform draws, and repeated pairs repeat their record. This is Game WI with $QR$ requests and cap 1. ∎

Part (a) needs a uniform tape, so hedging gives up the tolerance for non-uniform salts that we noted after Theorem 3. Part (b) is computational, lasts while $K$ stays secret, and does not hide which inputs repeat. It also covers a prover that has no random source, only its wallet's long-term seed. Such a prover hedges with a constant tape, and derives $K$ from the wallet's seed for this use alone, which adds one step to the reduction. Equal inputs then give equal proofs.

## 5. Re-proofs

Theorem 3 hides which witness of a statement was used. To hide which children were used, we must also keep them from showing in the statement, and from making the prover fail.

### Deferred claims and the pad

Unless its circuit has been preprocessed, a verifier reads the circuit's matrices, and a circuit has no room to read its own. So a recursive circuit takes each value that it needs from the matrices as advice, and records a *deferred claim* that the value is right. A sumcheck reduces all the claims of a step to one, which joins the statement, and which the last verifier tests outside the circuit. With a preprocessed circuit there are no claims, and the pad below is not needed.

Let $\mathbb{F}$ be a finite field, $`\mu:\{0,1\}^{n'}\to\mathbb{F}`$ a public table of all the matrices, and $\tilde{\mu}$ its multilinear extension. The claim that remains is $y=\tilde{\mu}(\rho)$, where $\rho$ is the vector of the sumcheck's challenges. So what parties hand each other is an *object* for $x$, written $o=(\pi,\rho,y)$, in which $\pi$ is a proof for the statement $(x,\rho,y)$.

The point $\rho$ is the danger. If it is hashed from the children, whoever holds them can recompute it and recognize the re-proof. A salt would not help us, since an arbitrary hash may ignore it. Instead we add a secret uniform *pad* to the challenges. For soundness, the prover must commit to the pad before it sees them. The challenge hash reads that commitment, and could cancel a pad that showed through it. So we commit with one more coset leaf.

### The circuit

A circuit is a straight-line program with constraints. Each wire is a public input, advice, or the output of a *total gate*: one whose constraints, for all values of its inputs, hold exactly when the output is the computed one. A product is total. An inversion is not, since zero has no inverse. All other constraints are *assertions*, and only these can fail for a prover who follows the program.

A claim is a tuple of wires $(D,y')$, and it is *true* if $y'=\sum_zE(D,z)\mu(z)$. Here $E$ is a fixed subprogram, one for each type of claim, that computes the weights from their short description $D$. A child's own $(\rho,y)$ is such a claim.

Our circuit has public input $(x,\rho,y)$ and defines a relation $`\mathcal{R}^{*}`$. It has three kinds of block.

- The *child blocks* are copies of one program, each in its own *slot*. Slot $l$ reads a triple $(\beta_l,x_l,o_l)$, with advice that is a fixed function of the triple and $\mu$, and outputs claims. The slot is in use if $\beta_l=1$, and is then meant to verify $o_l$ as an object for $x_l$.
- The *application block* $\Phi$ reads $x$, the pairs $(\beta_l,x_l)$ and private data $w$. It says how $x$ may arise: afresh, as a copy of a child's statement, or by a merge.
- The *accumulation block* reads $(x,\rho,y)$ and wires of the child blocks, among them the claims $`(D_{\iota},y'_{\iota})`$ for $`\iota<n''`$. Its advice is the draws and messages of the following sumcheck, and it computes everything else.

**Padded accumulation.** Let $A'$ and $V'$ be vector spaces over a finite field. The prover draws a uniform pad $\eta\in\mathbb{F}^{n'}$, a universal key $T':V'\to A'$, a uniform shift $k'\in A'$ and a uniform salt $s'\in V'$. It seals the pad as

```math
d'=h'(h_0(\eta)+k'+T's',s')\in\Sigma,
```

for any functions $h_0:\mathbb{F}^{n'}\to A'$ and $h':A'\times V'\to\Sigma$. The shift is not needed if $h_0$ is the identity. Put $\delta'=2^{\sigma}/|V'|$.

The challenge functions $G_0,G_1,\ldots$ read $x$, wires of the child blocks, $(T',k',d')$ and the messages so far. The powers of $G_0$ combine the claims into the single claim $\Gamma_0=\sum_zU(z)\mu(z)$, where

```math
U=\sum_{\iota}G_0^{\iota}E(D_{\iota},\cdot),\qquad\Gamma_0=\sum_{\iota}G_0^{\iota}y'_{\iota}.
```

For $i=1,\ldots,n'$, message $i$ holds the constant and quadratic coefficients of a polynomial $g_i$ of degree at most 2, which the prover takes from $`\sum_z(U\tilde{\mu})(\rho_{<i},\cdot,z)`$. The circuit gets the third coefficient from $`g_i(0)+g_i(1)=\Gamma_{i-1}`$, and puts $\Gamma_i=g_i(\rho_i)$. It asserts

```math
\rho_i=G_i+\eta_i\ \text{ for each } i,\qquad yU(\rho)=\Gamma_{n'}.
```

The prover reads each $G_i$ off the circuit's own gates, defines $\rho_i$ by its assertion, and sets $y=\tilde{\mu}(\rho)$. Only $(\rho,y)$ is published.

Our hypothesis on the circuit is that it really has this structure.

- **(S)** The slots are copies, and the blocks and functions read only what is listed above. The accumulation block computes $d'$, the $G_i$, the $\Gamma_i$ and $U(\rho)$ by total gates, and has no assertions but the displayed ones. Its wires for the $\Gamma_i$ and $U(\rho)$ equal the formulas above for all values of the messages, of $\rho$ and of the $G_i$, whether or not those come from the hash. $E(D,\rho)$ has formal degree at most 1 in each $\rho_i$.

### Admission and unlinkability

Suppose that we accepted children with a separate, fast verifier, and that it was more lenient than the circuit in some corner, such as a zero denominator, an encoding or a size cap. The maker of a child could aim for that corner, hand us the child, and watch for a re-proof that fails.

We close this gap by definition. $\mathrm{Check}(\beta,x,o)$ evaluates the child block itself, tests all its constraints, and tests each of its claims against $\mu$. We call this *admission*. An *input* consists of a triple for each slot and data $w$, and it is *valid* for $x$ if every triple passes $\mathrm{Check}$ and all the constraints of $\Phi$ hold. Unused slots hold a fixed *null triple* with $\beta=0$, which is checked once.

The algorithm $\mathrm{Derive}$ refuses an invalid input. Otherwise it runs the accumulation, computes all the wires $W$, and outputs $(\mathrm{Prove}((x,\rho,y),W),\rho,y)$. Its function $\mathrm{Out}$ includes a run of $\mathrm{Check}(1,x,\cdot)$ on the new object.

**Game UL.** Up to $Q$ times, adaptively, the adversary submits $x$ and two inputs that are valid for it, made in any way. It receives the output of $\mathrm{Derive}$ on input $b$.

**Lemma 9 (padded accumulation).** Assume (S). Parts (a) and (b) serve hiding, and (c) and (d) serve only soundness.

- (a) For every valid input and all draws, $W$ satisfies the circuit.
- (b) $\mathrm{KL}(\rho\Vert\text{uniform})\le\delta'$ for every input.
- (c) Let $\eta$ and the claims be fixed first, let one claim be false, and let each $G_i$ be uniform given all that precedes it. Then $y\ne\tilde{\mu}(\rho)$ or an assertion fails, up to errors of $(n''-1)/|\mathbb{F}|$ at $G_0$ and $2/|\mathbb{F}|$ at each later $G_i$.
- (d) Openings of one $(T',k',d')$ to two different pads give a collision of $h'$ or of $h_0$.

*Proof.* (a) The child and application blocks read no draws, and hold because the input is valid. The constraints of total gates always hold, and $\rho_i$ is defined by its assertion. That leaves the last assertion. The claims are true, so $\Gamma_0=\sum_zU(z)\mu(z)$. Both $U$ and $\tilde{\mu}$ are multilinear, so each honest polynomial has degree at most 2 and sums to $`\Gamma_{i-1}`$. Hence $`\Gamma_{n'}=U(\rho)\tilde{\mu}(\rho)`$.

(b) By Lemma 2, $(\eta,T',k',d')$ has divergence at most $\delta'$ from a distribution in which $d'$ is independent of the rest. There, $G_i$ is a function of $`(T',k',d',\rho_{<i})`$, which is independent of $\eta_i$. So each $\rho_i$ is uniform given those before it.

(c) The error in $\Gamma_0$ is a non-zero polynomial in $G_0$, of degree below $n''$. A wrong $g_i$ meets the right one at two points at most. If the error survives every round and the assertions hold, then $`yU(\rho)=\Gamma_{n'}\ne U(\rho)\tilde{\mu}(\rho)`$.

(d) $h_0(\eta)$ is a function of $T'$, $k'$ and the preimage of $d'$. ∎

**Theorem 10 (unlinkability).** Assume (S), and (PWI) for $`\mathcal{R}^{*}`$. For all functions, each $x$ has a distribution $`\mathcal{D}^{*}(x)`$ with $`\mathrm{KL}(\mathrm{Derive}\Vert\mathcal{D}^{*}(x))\le\delta'+RN\delta`$ for every valid input. The advantage in Game UL is at most

```math
\varepsilon^{*}=\sqrt{2Q(\delta'+RN\delta)}.
```

Every output passes $\mathrm{Check}$, unless its proof is $\bot$. If each attempt draws its own pad, read $R\delta'$ for $\delta'$. Section 4 then applies, with $\eta$, $k'$, $T'$ and $s'$ among the draws, and with $\mu$ and the input inside $\mathrm{in}$.

*Proof.* Let $`\mathcal{D}^{*}(x)`$ draw a uniform $\rho$, set $y=\tilde{\mu}(\rho)$, and draw $\pi\sim\mathcal{D}(x,\rho,y)$, or set $\pi=\bot$ if that statement has no witness. By Lemma 9(a), the real proof given $\rho$ is a mixture of distributions $\mathrm{Prove}((x,\rho,y),W)$ with valid $W$. By Theorem 3(a) and convexity, its divergence from $\mathcal{D}(x,\rho,y)$ is at most $RN\delta$. The chain rule adds $\delta'$ for $\rho$, by Lemma 9(b), and the game follows as in Theorem 3.

If each attempt has its own pad, chain the case of cap 1. Section 4 uses only that case, its conditions on what is read, and the fact that an attempt is a function of $\mathrm{in}$ and its draws. Its bounds hold with $`\varepsilon^{*}`$ for $\varepsilon$. ∎

Neither depth nor soundness enters the proof, so a forged child that passes $\mathrm{Check}$ is as good an input as an honest one. A fresh proof is the case with no slot in use, and it looks like a re-proof of its statement because one circuit makes both. Children may also come from other circuits, which need not hide, if admission and $\mathrm{Out}$ run the child block of every circuit that may consume the object. And the IOP's public input may be a hash of $(x,\rho,y)$, computed by total gates.

The theorem compares valid inputs to a single step, which asks four things of a system that uses it.

- A party runs $\mathrm{Check}$ on receipt, before any secret decides how the object will be used. This costs a witness generation and a pass over $\mu$. Consensus must use $\mathrm{Check}$ too, or an object that a faster verifier passes can visibly block those who use it.
- $\Phi$ reads $x_l$ beside the other slots and the secret $w$, so it is a second place where a child could cause a failure. Admission needs a public test of $x_l$, after which the verdict of $\Phi$ does not depend on fields that the child's maker chose.
- The prover computes exactly what the circuit does, even where it uses a fast routine for $E(D,z)$.
- If a release takes several steps, the earlier ones must stay private. An inner object, or its abort, may show its own statement.

Completeness (honest attempts and the null triple pass $\mathrm{Check}$) is a property of each circuit, and Lean proves it for the circuit that Section 6 builds. Soundness would need the $G_i$ to bind the claims, the messages, $(T',k',d')$ and a digest of $\mu$ carried in $x$. Against quantum provers it would need *collapsing* hashes, [Unruh](https://eprint.iacr.org/2015/361)'s quantum strengthening of collision resistance. Even then, a circuit that computes its own challenge hash [leaves the random-oracle model](../../07-recursion.md), and that is the setting in which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir.

### What hiding the depth costs

A soundness argument would extract a child from a proof, then a grandchild, and so on down to fresh proofs. But if all re-proofs of $x$ have nearly the same distribution, nothing marks a child as coming before its parent. Unless aborts are common, two typical objects form a *cycle*: each can be explained as a re-proof of the other.

**Proposition 11 (what hidden depth costs).**

- (a) Take any scheme, and a statement $x$ that has an accepted object. For every accepted $o$, let $\mathrm{Derive}(x,o)$ be $\bot$ or accepted, and within statistical distance $\varepsilon_0$ of one distribution $`\mathcal{D}^{*}`$. Then with probability at least $`1-2\mathcal{D}^{*}(\bot)-4\varepsilon_0`$, two independent samples of $`\mathcal{D}^{*}`$ are each a possible output of $\mathrm{Derive}$ on the other.
- (b) Let statements hold an integer $\vartheta\ge 0$, and let every $\Phi$ assert $`\vartheta_l<\vartheta`$ for the slots in use. Then Theorem 10 still holds, and chains of children from $x$ have length at most $\vartheta$.

*Proof.* (a) Each sample is accepted, except with probability $`\mathcal{D}^{*}(\bot)+\varepsilon_0`$. Given an accepted sample $o$, the other misses the support of $\mathrm{Derive}(x,o)$ with probability at most $\varepsilon_0$. (b) Theorem 10 allows any $\Phi$, and $\vartheta$ falls at each step. ∎

So no hidden counter can order objects unconditionally, and an unbounded extractor that never errs on one layer may still loop. Part (b) makes the counter public instead. Honest parties set $\vartheta$ from a public clock or from their role, which then shows, and admission must bound $\vartheta_l$. A re-proof now changes $x$.

The counter bounds the depth of a history but not its size, nor the extractor's time. Under a knowledge assumption each level's extractor may be polynomially larger than the last, so the usual analyses reach only constant depth, as [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) recall in their Section 1. The counter then ends the descent without making it efficient. The costs of straight-line extractors only add, but a union bound over one extraction per step still loses $\log_2$ of the number of steps, in bits. Theorem 1 of [the twins of a proof cycle](../recursion/proof-cycle-twins.md) and Theorem 4 of [proof-carrying data with a low-degree oracle](../recursion/low-degree-oracle-pcd.md) avoid that loss in their models.

### Zero knowledge

WI alone does not hide which note was spent. A spend's statement holds the note's *nullifier*, or serial number, and nobody knows a second note that has it. The technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) gives every statement a second witness, a *simulation trapdoor*. Ours is a second preimage of a public string. Nobody generates a secret: the string is random and much longer than a digest, so a second preimage almost surely exists. Whoever found one could forge proofs.

Let $`h'':\{0,1\}^{\Lambda}\to\Sigma`$ be any function, and $\omega$ a public uniform string that is independent of it. We give $\Phi$ a further branch, which accepts $x$ if the data holds an $\omega'\ne\omega$ with $h''(\omega')=h''(\omega)$ and if $x$, the slots and the other data pass a *guard*. One guard asks that no slot be in use. Another asks that $\Phi$ accept the slots and the data for some statement, so the branch overrides the output of a step. With the counter of Proposition 11(b), that guard must also assert $`\vartheta_l<\vartheta`$ for the slots in use. The simulator $\mathrm{Sim}(x)$ is $\mathrm{Derive}$ on null triples, $\omega'$ and other data that is fixed once. It is non-uniform, since it must be given $\omega'$.

**Theorem 12 (non-uniform zero knowledge).** For every value of $\omega$, assume the hypotheses of Theorem 10, that the null triple passes $\mathrm{Check}$, and that the input of $\mathrm{Sim}$ passes the guard for every $x$. Probabilities and advantages are taken over $\omega$ too.

- (a) A second preimage $\omega'$ exists, except with probability $2^{\sigma-\Lambda}$.
- (b) Let an adversary submit, up to $Q$ times and adaptively, a statement $x$ and an input that is valid for it. It tells the outputs of $\mathrm{Derive}$ on its inputs from those of $\mathrm{Sim}(x)$ with advantage at most $`\varepsilon^{*}+2^{\sigma-\Lambda}`$.
- (c) Let two challengers each call $\mathrm{Derive}$ $Q$ times and use the outputs freely, and let their inputs be valid even if $\mathrm{Sim}$ answers instead. Suppose that when $\mathrm{Sim}$ answers, an adversary tells them apart with advantage at most $\varepsilon'$, for each $\omega$ that has a second preimage. Then its advantage when $\mathrm{Derive}$ answers is at most $`\varepsilon'+2\varepsilon^{*}+2^{\sigma-\Lambda}`$.
- (d) Every witness either meets $\Phi$ without the branch, or holds a second preimage of $\omega$.

*Proof.* (a) $h''$ is injective on the strings that have no second preimage, so there are at most $2^{\sigma}$ of them. (b) Once $\omega'$ exists, the input of $\mathrm{Sim}$ is valid for every $x$, so this is Game UL. (c) Fix such an $\omega$, and on each side let the challenger and the adversary play Game UL together. (d) This is the definition of the branch. ∎

A ledger uses part (c), with two challengers that spend different notes. $\mathrm{Sim}$ reads only statements, so $\varepsilon'$ measures how well the statements hide, in a game whose proofs come from a forger who holds $\omega'$. That $\varepsilon'$ is small is a computational hypothesis on the ledger. If the statements hide statistically when $`\mathcal{D}^{*}`$ answers, no trapdoor is needed.

We take $\Lambda\ge\sigma+256$. The branch costs one hash call and a string that nobody chose, and soundness must now assume that $\omega'$ is hard to find. It would forge undetectably in every circuit that shares $\omega$, and for a random function with $\sigma=256$ the search takes $2^{256}$ queries, or $2^{128}$ quantum ones. For the same reason nobody can run $\mathrm{Sim}$, or test the branch at the real $\omega$.

We leave two stronger properties open. One is simulation extractability, both for this branch and under recursion; Theorem 6 of [the hiding binary-field IOP](hiding-binary-iop.md) proves it for one layer with a preimage branch, in the random-oracle model and against classical attackers. The other is adaptive soundness from a falsifiable assumption. [Pass](https://doi.org/10.1007/978-3-642-36594-2_19) shows a barrier to black-box proofs of that for statistical non-interactive zero knowledge, and [Lu and Pappu](https://eprint.iacr.org/2024/1847) carry it to a quantum setting.

## 6. A small instance

Here is an IOP for which hiding and soundness can both be proved in a page. It is a variant of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover encodes its witness in polynomials with $t$ spare degrees of freedom, so that $t$ openings show nothing, and it adds a random polynomial to each combination that it sends. These masks work at every challenge, so no view is bad.

Let $\mathbb{K}=\mathbb{F}$, and fix a set $I\subset\mathbb{F}$ of size $\lambda\ge 1$. A witness is $2\kappa$ vectors $w_i\in\mathbb{F}^I$, which define $\kappa$ entrywise products $`w_{2\kappa+i}=w_i\circ w_{\kappa+i}`$. The relation is $`M(w_1,\ldots,w_{3\kappa})=\hat{x}`$, where $\hat{x}=(1,x,0,\ldots)$ and $M$ is a public matrix with $n_M$ rows. The leaves are indexed by a set $L\subset\mathbb{F}\setminus I$ of size $N$, and the verifier makes $t\ge 1$ queries. Put $\lambda_0=\lambda+t$, $\lambda_1=2\lambda_0+\lambda-2$ and $\Delta=\lfloor(N-\lambda_1)/3\rfloor$, and assume $\Delta\ge 0$.

1. For $i\le 2\kappa$, the prover draws $`\hat{w}_i`$ uniformly among the polynomials of degree below $\lambda_0$ that equal $w_i$ on $I$, and it puts $`\hat{w}_{2\kappa+i}=\hat{w}_i\hat{w}_{\kappa+i}`$. It draws $\varphi_0$ and $\varphi_1$ uniformly, of degrees below $\lambda_0$ and $\lambda_1$, subject to $\sum_I\varphi_1=0$. Leaf $\zeta\in L$ is $`(\hat{w}_1,\ldots,\hat{w}_{2\kappa},\varphi_0,\varphi_1)(\zeta)`$. The challenge is $\alpha\in\mathbb{F}^{2\kappa}$ and $\xi\in\mathbb{F}$.
2. Let $\Xi=(\xi,\ldots,\xi^{n_M})$, and let $M_i$ be the polynomial of degree below $\lambda$ that interpolates block $i$ of $\Xi M$ on $I$. The prover sends $`\psi_0=\varphi_0+\sum\alpha_i\hat{w}_i`$ and $`\psi_1=\varphi_1+\sum_{i\le 3\kappa}M_i\hat{w}_i`$, as $\lambda_0$ and $\lambda_1$ coefficients. The challenge is $t$ independent points of $L$.
3. The prover opens those leaves. The verifier checks both equations at each point, and checks that $\sum_I\psi_1=\langle\Xi,\hat{x}\rangle$.

The first equation tests that the sealed words are close to polynomials, and the second tests the relation. For the first we need *correlated agreement*: if a random combination of words is often close to a code, then all the words are, with their errors in one small set of positions. The following form is after Roth and Zémor. Compare Lemmas 4.3 and 4.4 of the Ligero paper and, for lines, Theorem 2.1 of [Diamond and Posen](https://eprint.iacr.org/2023/630).

**Lemma 13 (correlated agreement).** Let a linear code in $\mathbb{F}^N$ have distance above $3\Delta$, and call a word *close* if it is within $\Delta$ of the code. If more than a fraction $(\Delta+1)/(|\mathbb{F}|-1)$ of the vectors $\alpha$ make $\upsilon_0+\sum\alpha_i\upsilon_i$ close, then all the $\upsilon_i$ agree with codewords outside one set of at most $\Delta$ positions.

*Proof.* First take a line $\upsilon_0+\alpha\upsilon_1$ on which $\Delta+2$ values of $\alpha$ give close points. Subtract the line through the codewords nearest to two of them. Now $\upsilon_0$ and $\upsilon_1$ have a joint support of size $N_0\le 2\Delta$. The codeword near any close point has weight at most $3\Delta$, so it is 0, and the point vanishes on at least $N_0-\Delta$ positions of the support. Each position vanishes for at most one $\alpha$. So $(\Delta+2)(N_0-\Delta)\le N_0$, which gives $N_0\le\Delta$.

Now take the whole space. The fraction must be below 1, so a line has more than $\Delta+2$ points. If some point were not close, each line through it would have at most $\Delta+1$ close points, which contradicts the hypothesis. So take a point at the largest distance $`\Delta^{*}\le\Delta`$ from the code. On each line through it, the first part with $`\Delta^{*}`$ gives a set of at most $`\Delta^{*}`$ positions. That set contains the point's errors, so it is the same for every line. ∎

**Theorem 14 (the Ligero variant).**

- (a) The protocol is complete for all masks and challenges, has (PWI) with every view good, and needs no shift.
- (b) Its round-by-round knowledge errors are $\max\left(\frac{\Delta+1}{|\mathbb{F}|-1},\frac{n_M}{|\mathbb{F}|}\right)$ and $\left(1-\frac{\Delta+1}{N}\right)^t$.

*Proof.* (a) Completeness follows from $`\sum_I\sum_iM_i\hat{w}_i=\Xi Mw`$. For (PWI), fix all the challenges. A polynomial of degree below $\lambda_0$ can take any values on $I$ and $t$ more points, so the opened $`\hat{w}_i(\zeta)`$ are uniform. Given the $`\hat{w}_i`$, the polynomial $\psi_0$ is uniform and $\psi_1$ is uniform subject to its sum. The opened values of $\varphi_0$ and $\varphi_1$ follow from the checks. Finally, each leaf is uniform, even in its last entry, since $\varphi_1$ may move by multiples of the vanishing polynomial of $I$.

(b) Suppose first that the sealed words other than $\varphi_1$ do not agree with polynomials of degree below $\lambda_0$ outside one set of $\Delta$ points. Call $\alpha$ bad if the combined word is close, and apply Lemma 13.

Otherwise the extractor decodes the $`\hat{w}_i`$ and outputs their values on $I$. Suppose that $Mw\ne\hat{x}$, and call $\xi$ bad if some $\psi_1$ with the right sum meets its equation on $N-\Delta$ points. For two bad values $\xi$ and $\xi'$, subtract the equations, which cancels $\varphi_1$. Then $`\psi_1-\psi'_1`$ and $`\sum(M_i-M'_i)\hat{w}_i`$ agree on $N-3\Delta\ge\lambda_1$ points, so they are equal. Summing over $I$ shows that $\langle\Xi,Mw-\hat{x}\rangle$ has one value at all bad $\xi$. It is a non-constant polynomial of degree at most $n_M$, so at most $n_M$ values are bad.

In either case, if the challenge is not bad, then the sum of $\psi_1$ is wrong or an equation fails on $\Delta+1$ points, which all $t$ queries must miss. ∎

This IOP is also a natural example for Theorem 5. When the $t$ points are distinct, the view and the witness fix all the masks, and two witnesses differ on more than $N-\lambda_0$ leaves.

**Recursion.** The verifier reads $M$ only for the values $`\sum M_i(\zeta)\hat{w}_i(\zeta)`$. Each is a claim on $\mu=M$, whose weights are the tensor product of $\Xi$, the column $`(\hat{w}_i(\zeta))_i`$ and the Lagrange basis at $\zeta$. Pad $\mu$ with zeros to a cube, so that the weights at padded positions do not matter. Let $D$ hold the powers $\xi^{2^i}$, the column and the Lagrange values, which prefix and suffix products give without division. Then $E$ is the product of $\xi\prod_i(1+\rho_i(\xi^{2^i}-1))$ and two interpolations, on disjoint variables.

Now let the hashes be built from products, and let the hash that picks the queries take its values in $L$. If $L$ is the group of $N$-th roots of unity and $|\mathbb{F}|=q$, the map $h\mapsto h^{(q-1)/N}+1-h^{q-1}$ arranges that for any hash. Then (S) holds, with $R=1$.

[Lean](../../lean/zero-knowledge/unlinkable-reproofs/) builds this circuit over a prime field, with two slots and any $\Phi$ made of products. Its keys are uniform matrices, and its proofs list all $N$ digests in place of a Merkle tree. The table $\mu$ is the matrix of the circuit itself. An object passes $\mathrm{Check}$ exactly when the compiled verifier accepts $\pi$ and $y=\tilde{\mu}(\rho)$. The null triple passes, and so does the first attempt of $\mathrm{Derive}$ on every valid input, so outputs can be children again. Theorem 10 then holds as soon as the sizes fit, which is mainly a count of gates.

At a round error of $2^{-128}$, with $N=16\lambda$ and $t=281$, [we estimate](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that a circuit with Merkle paths needs billions of gates to hold two of its own verifiers. The circuit in Lean fits in $\kappa\lambda=2^{38}$ products, at $\lambda=2^{20}$, if each hash spends at most 75 products on each field element that it reads or writes, and $\Phi$ at most $2^{30}$ in all. This allows statements of $2^{10}$ elements, $2^{20}$ elements of private data and $2^{20}$ assertions in $\Phi$ (`Par.Large` has all the sizes). Over a field of at least $2^{192}$ elements, with digests of two elements and salts of four, its advantage in Game UL is at most $2^{-128}$ for $Q\le 2^{64}$ (`recursive_large_fits`, `recursive_large`). The structure can also be seen at small scale. [A toy version](../../code/zero-knowledge/unlinkable-reproofs/toy_recursion.py), with a 31-bit field and $t=2$, does it in 24,967 gates. It passes a check of (S), and merges under four hashes, two of which are constant.

## 7. The prototype

[Our prototype](../../code/zero-knowledge/unlinkable-reproofs/) uses a much more efficient IOP, a sumcheck protocol with $|\mathbb{K}|=2^{64}$ and $|\mathbb{F}|=2^{192}$ that Appendix F specifies, and it hashes with BLAKE3. It follows Section 5, with admission by the circuit's constraints and a new pad in each attempt, and its attempts are hedged and use the tree generator. We call it the *padded-challenge variant*. Appendix D gives a *padded-message variant* of the same protocol, which pads the sumcheck's messages instead. Padding takes [20 of the circuit's 3,749](../../code/zero-knowledge/unlinkable-reproofs/prototype/checks.out) *hash calls* (BLAKE3 compressions) here, and [34 of 3,763](../../code/zero-knowledge/statistical-unlinkability/prototype/counts.out) there.

There is one circuit, with two slots and no counter $\vartheta$. Its $\Phi$ is a toy of 24 hash calls that accepts every $x_l$, so a real spend would be proved by another circuit and enter as a child. It includes the trapdoor branch, with the guard that overrides a step's output, and with digits of pi for $\omega$. That string is a constant, so Theorem 12 applies only heuristically.

**Hiding.** The parameters are $a=54$, $\ell=576$, $\delta'=\delta$, $t=56$ and $R=4$, with $`\ell^{*}=832`$ and $\nu=8$ for the generator and $\ell_0=256$ for hedging. The protocol meets the hypotheses of our theorems as follows.

- (PWI) is Theorem F.2. $\mathrm{Good}$ depends only on the challenges, and fails with probability below $2^{-184}$ for uniform ones. All other aborts are public too.
- Leaves are sealed only in the first round and are already uniform, so there is no shift. A later, unsalted tree holds a masked vector, which counts as a clear message.
- Each attempt has a fresh $T$ and a fresh public nonce. Besides their leaf, the leaf hashes read only a tag of $x$ and the nonce. Challenges read the sealed tree only through one 32-byte root, as Theorem 6 requires.

That leaves (S), which [we test](../../code/zero-knowledge/unlinkable-reproofs/structure-check/) on a copy of the circuit whose wires are tagged with what they read. The read lists hold, the slots are copies, and $E$ is multilinear in all its 40 variables. Every assertion but the last lies in a slot or in $\Phi$, including the divisions that prepare $D$. Apart from that last assertion, the accumulation's draws reach only constraints that cannot fail: those of total gates (hash calls among them), those that name, copy or publish a computed value, and those that a constant switches off. The accumulation's formulas, of degree at most 47, hold at three random points.

So, given (S) and a hardware source that is exactly uniform, which its conditioning achieves only heuristically, an adversary in Game UL has advantage at most [$2^{-148.5}\sqrt{Q}$](../../code/zero-knowledge/unlinkable-reproofs/figures.py) against the prover as specified, whatever the hash. That the code follows the specification, and is deterministic given its tape, is tested.

That bound leaves almost no room for a flaw in the source. Let the entropy of each tape, given $K$, $\mathrm{in}$ and the past, fall short of its $5.5\cdot10^6$ bits by a fraction $\gamma$. Its relative entropy from uniform is then about $5.5\cdot10^6\gamma\ln 2$, and over $QR$ tapes the chain rule and Pinsker's inequality add [at most $2^{12.5}\sqrt{\gamma Q}$](../../code/zero-knowledge/unlinkable-reproofs/figures.py) to the advantage. That is about $2^{-3.5}\sqrt{Q}$ at $\gamma=2^{-32}$, and it comes down to the bound above only near $\gamma=2^{-322}$. A source with enough min-entropy can use Proposition 7. Otherwise Theorem 8(b) remains. There the prototype's $F$ expands a 256-bit key that it derives for each attempt, so $`\mathrm{Adv}_{\mathrm{prf}}`$ grows with $Q$, as it does for the seeds of Appendix C.

The bound is weaker for the 81 kB variant of our recursive design, which checks payments inside hash-based proofs that anyone can merge. Its salts are shorter, and on true randomness its bound would be $2^{-116.7}\sqrt{Q}$ over $Q$ steps, under the assumptions of [its own hiding analysis](proof-cycle-node-hiding.md).

**Costs.** An object takes 109 kB in either variant. In the padded-message variant, one more step compresses it to a final proof of 68 kB, which cannot be merged again. That step does not hide, so an unlinkable release needs a fresh, private re-proof as its child (Appendix G). Compared with plain 32-byte salts, [we compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that the tagged coset leaves add 2,768 bytes to the proof. They add $ae+te=990$ products to the verifier, and 65 hash calls: one for each of the 56 opened leaves, and 9 for the key and nonce.

[The times below](../../code/zero-knowledge/unlinkable-reproofs/prototype/bench.out) are for one attempt, and are medians of nine runs on one core of a 2.9 GHz Xeon 8375C. The hardware source is its RDSEED instruction. A merge also needs its two children admitted on receipt.

| Step | Time | For comparison |
|-|-|-|
| Merging two admitted children, and checking the output | 0.57 s | 0.38 to 0.41 s for [the padded-message variant](../../code/zero-knowledge/statistical-unlinkability/prototype/bench.out) on seeded randomness |
| Of that, drawing 0.69 MB from the hardware source | 87 ms | 2.1 s for the 17.0 MB without the generator |
| Of that, hedging and the tree generator | 23 ms | |
| Admitting a child by the circuit's constraints | 57 ms | 7 ms to verify it outside the circuit |

**Soundness.** Theorem 1 of [the hiding binary-field IOP](hiding-binary-iop.md) gives the round-by-round errors of this IOP. With a code of rate about 1/15, decoding within the [Johnson radius](../../06-short-proofs.md) and 19 bits of grinding, [we compute](../../code/zero-knowledge/unlinkable-reproofs/prototype/checks.out) 128.2 bits per round for ideal challenges, against the 128 of [profile P1](../../conventions.md#security-bounds). That figure belongs to the IOP. Soundness under recursion remains an assumption, and Section 5 says what it would need.

## 8. Related work

**Hiding leaves.** Section 5 of the [Ligero paper](https://eprint.iacr.org/2022/1608), following [Ishai, Mahmoody and Sahai](https://doi.org/10.1007/978-3-642-28914-9_9), puts a statistically hiding commitment at each Merkle leaf, and [Bootle et al.](https://eprint.iacr.org/2017/872) also compile proofs with such commitments. [Hofheinz](https://eprint.iacr.org/2008/168) shows that when some such commitments are opened on request the others stay hidden, and derives WI for proofs that commit and then open uniform, independent values (Theorems 4.11 and 6.7). With Lemma 1, a commitment at each leaf already gives a form of Theorem 3, with one key per leaf and a loss of $N$ in place of $\sqrt{N}$. [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) hide leaves with plain salts in a random oracle, and simulate by programming it.

A coset leaf is a [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment, as in Definition 18 of [Unruh](https://eprint.iacr.org/2015/361), who notes that Damgård, Pedersen and Pfitzmann found nearly the same commitment earlier. That definition hashes $4\sigma+2\log_2|A|+4$ bits, of which all but $\log_2|A|$ play the part of the salt: [4,484 bits](../../code/zero-knowledge/unlinkable-reproofs/figures.py) for the prototype's leaves, against our 576. We also use one key $T$ for all leaves, much as [Bellare and Tessaro](https://eprint.iacr.org/2012/022) reuse one seed for all blocks of a message. Lemma 2 is a form of [Dodis and Smith](https://doi.org/10.1145/1060590.1060688)'s crooked leftover hash lemma, which [Boldyreva, Fehr and O'Neill](https://eprint.iacr.org/2008/352) generalize. The square root comes from the chi-squared method of [Dai, Hoang and Tessaro](https://eprint.iacr.org/2017/537) (their Lemma 3).

**Hiding without programming.** For three moves, [Cramer, Damgård and Schoenmakers](https://doi.org/10.1007/3-540-48658-5_19) show that perfect honest-verifier zero knowledge gives WI, and [Yung and Zhao](https://doi.org/10.1007/978-3-540-72540-4_8) show that WI survives Fiat–Shamir. [Ciampi, Persiano, Siniscalchi and Visconti](https://eprint.iacr.org/2015/770) recall these as their Theorems 1 and 5, and Lemma 1, for more moves, is folklore. [Fouque et al.](https://eprint.iacr.org/2023/334) get zero knowledge without programming for protocols of many rounds, and [Fuchsbauer and Sefranek](https://eprint.iacr.org/2026/200) get it for Plonk. Our trapdoor branch is like the puzzle branch of [Badertscher et al.](https://eprint.iacr.org/2024/1549). A form with no public string is due to [Barak and Pass](https://doi.org/10.1007/978-3-540-24638-1_7), and [Bitansky and Lin](https://eprint.iacr.org/2018/613) develop it.

**Re-proofs.** Unlinkability is known as *derivation privacy*, and [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506) obtain it by proving again. [Chakraborty et al.](https://eprint.iacr.org/2025/311) extend it to a hidden, unbounded depth, and rule out cycles with a new, non-falsifiable assumption. Our Theorem 10 has the shape of their Theorem 6. [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) give the theory of accumulation, and [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) give concrete bounds for recursion. [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) pad a sumcheck's messages, as Appendices D and F do. Our [barriers for rerandomizing proofs](rerandomising-proof-barriers.md) constrain schemes whose hash is only an oracle.

**Randomness.** Theorem 6 shapes Nisan's generator to a tree. Proposition 7 follows [Dubrov and Ishai](https://doi.org/10.1145/1132516.1132615)'s idea that a test with a short output can be fooled with little randomness, which [Nuida and Hanaoka](https://eprint.iacr.org/2010/329) and [Applebaum and Golombek](https://eprint.iacr.org/2021/605) also discuss. The construction of Theorem 8 is like the hedged extractors of [Bellare and Tackmann](https://eprint.iacr.org/2016/290), but when the key is known it asks for a uniform tape, where they ask only for an unpredictable one. [Bellare et al.](https://eprint.iacr.org/2012/220) named hedging against bad randomness, and brought it to public-key encryption. Proofs that survive resets are due to [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022). [Goyal and Song](https://eprint.iacr.org/2019/240) study correlated tapes. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study provers whose randomness is partly reset, and defend them with a pseudorandom function.

## 9. Lean

[The Lean for the main text](../../lean/zero-knowledge/unlinkable-reproofs/) has a form of each of results 1 to 14, and its README gives their names and scope. The central ones are `wi_game_bound`, for Theorem 3(b), and `circuit_wi_rows`, for Theorem 10 with one pad per proof. They assume (PWI), universal keys and true randomness, and the second takes (S) as a description of what the circuit's relation accepts. The adversary is a randomized function of the classical history. The recursive circuit of Section 6 meets the hypotheses of both (`recursive_unlinkable`).

The same folder defines the protocol of Appendix F, with both extensions, and proves Lemma F.1 and Theorem F.2 for it (`protocol_claim`, `protocol_supports`, `protocol_hides`). At the two-slot shape of Appendix G, with a cap of four attempts, the advantage in Game WI is at most $2^{-149.5}\sqrt{Q}$, or $2^{-148.5}\sqrt{Q}$ with the tree generator (`two_slot_wi`, `two_slot_tree`). For Game UL, `circuit_wi_hedged` composes Theorem 10 with a pad and a nonce for each attempt, the tree generator and hedging on uniform tapes (Theorem 8(a)). It assumes that all leaves are sealed in one round, that challenges read them only through the root, and that an attempt is a function of its input and of one uniform group element. With this protocol as the IOP it gives the $2^{-148.5}\sqrt{Q}$ of Section 7 (`two_slot_ul`). There the circuit is any one with the shape of (S) whose computed wires form a valid table for every key $T'$ and shift $k'$ that the prover can draw, and that is what Section 7 tests on the prototype.

The games are also tested from the other side. For an IOP that seals its witness in every leaf, and some leaf hash, an adversary in Game WI reaches the bound of Theorem 5(a) (`wi_game_tight`). Adversaries win against plain salts, a missing shift, a statistical error in (PWI), a pad under a plain salt, admission that skips the claims, and tapes that break the rule of Theorem 8(b).

[The Lean for the appendices](../../lean/zero-knowledge/statistical-unlinkability/) has Lemmas B.1 to B.3. Its `compilation_theorem` and `compilation_adaptive` give Theorem C.1 in statistical distance, for a deterministic classical adversary. A uniform nonce, and challenges that read opened salts, are covered when all leaves are sealed in one round (`compilation_nonce`). It also has the argument of Theorem F.2 in an abstract model, for any binary fields and index sets, with Lemma F.1 as a hypothesis (`instance_view_law`, `instance_hiding`). The other results of the appendices are proved on this page.

## Appendix A. The compiler without shifts

The appendices add three things to the main text. The first is a form of the compiler that needs no shifts (Appendices A to C). The second is another way to pad a re-proof, with zero knowledge to go with it (D and E). The third is the prototype's protocol, and what it costs (F to H).

### Leaves that are already uniform

A shift makes each leaf uniform before it is hashed, but an IOP's own masks may do that already. If the leaves are the values of a polynomial whose constant coefficient is an independent uniform mask, then each leaf on its own is uniform, however closely it is tied to the others. The prototype's leaves are of this kind. Write $`f_i=(f[j])_{j\in J_i}`$ for the leaves of round $i$. The general condition is:

- **(U)** For every $(x,w)\in\mathcal{R}$, every round $i$ and every fixed $`c_{<i}`$, each leaf $f[j]$ of that round is uniform on $A$ and independent of the past $`(m_{<i},f_{<i})`$.

Nothing is asked of two leaves of one round together. Their difference may be the witness itself.

### The prover

In the appendices the salts may lie in any abelian group $V$ of size $2^{\ell}$, so that $\ell$ need not be a whole number of field elements. A key is a random additive map $T:V\to A$, and it is universal if $Ts$ is uniform for each $s\ne 0$. As before, $\delta=2^{\sigma-\ell}$.

An attempt is that of Section 2, with no shifts. It may also draw a public value $\mathsf{nonce}$, from a fixed distribution and independently of the other draws, which the leaf hashes may read. For $j\in J_i$ it computes

```math
d_j=h_{x,\mathsf{nonce},j}(f[j]+Ts_j,s_j),\qquad c_i=H_i(x,T,\mathsf{nonce},m_{\le i},d_{J_{\le i}},s_{O_i}).
```

The record holds $\mathsf{nonce}$ in place of the shifts, and the verifier decodes an opened leaf $(u',s)$ as $u'-Ts$. In the appendices $R$ is always the cap on attempts.

The three conditions of Section 2 still apply. The leaf hashes read only $x$, $\mathsf{nonce}$, $j$ and the coset leaf. The prover aborts on a bad view, and otherwise only as its record dictates. And all provers use the same total functions, so grinding takes the least value that works, and gives $\bot$ if there is none below a fixed limit. The verifier does not check this last rule, so it is up to each prover to keep it.

Game WI is unchanged. It says nothing about a statement that has only one witness, for which even a prover that sends the witness in the clear has (PWI).

## Appendix B. Shifts, keys and the leaf bound

Condition (U) excludes no IOP, because shifts supply it. The prover of Section 2 is that of Appendix A, run on an IOP that has been shifted as follows.

**Lemma B.1 (shift).** Take an IOP with (PWI). In each round $i$, let the prover draw a fresh uniform $k_i\in A$, append it to $m_i$, and seal $f[j]+k_i$ in place of $f[j]$. The new IOP has (PWI) and (U).

*Proof.* The shift $k_i$ is independent of the past and of $f[j]$, which gives (U). Opened values are still public, since $k_i$ is. The new view $(v,k)$ has probability $p_w(v)|A|^{-n}$, so (PWI) holds with the same predicate. ∎

**Lemma B.2 (keys).** A uniform $a\times e$ matrix over $\mathbb{K}$, the Hankel matrix of Section 2, and the Toeplitz matrix that reverses its columns are universal keys on $\mathbb{K}^e$. So are their restrictions to any subgroup $V$ of $\mathbb{K}^e$.

*Proof.* For a uniform matrix and $s\ne 0$, the entries of $Ts$ are independent and uniform. Section 2 treats the Hankel matrix. Reversing the columns reverses the entries of $s$, which keeps it non-zero. And universality is a condition on each non-zero salt, so it passes to subgroups. ∎

For uniform salts, Lemma 2 has a slightly sharper form.

**Lemma B.3 (coset leaf, uniform salts).** Let $h:A\times V\to\Sigma$ be any function. Let $P$ be the distribution of $h$ on a uniform input, and $`P_{T,u}`$ that of $h(u+Ts,s)$ for a uniform $s$. For a universal $T$ and an independent uniform $u\in A$,

```math
\mathbb{E}\,\chi^2(P_{T,u}\Vert P)\le(|\Sigma|-1)/|V|.
```

*Proof.* Fix a digest $d$ with $P(d)>0$, since no other can occur. As in Lemma 2, the indicators $X_s$ of $h(u+Ts,s)=d$ are pairwise independent. Their means $p_s$ average to $P(d)$, so their squares average to at least $P(d)^2$. Hence

```math
\mathbb{E}\,(P_{T,u}(d)-P(d))^2=\frac{1}{|V|^2}\sum_sp_s(1-p_s)\le\frac{P(d)-P(d)^2}{|V|}.
```

Divide by $P(d)$ and sum over $d$. ∎

We [computed the mean exactly](../../code/zero-knowledge/statistical-unlinkability/coset_leaf.py) for small Hankel keys over $\mathrm{GF}(8)$. For the random functions $h$ that we tried, it is within 2% of the bound. It is more than twice the bound if $u$ is instead the worst value for each key, so the hypothesis on $u$ cannot be dropped.

## Appendix C. Witness indistinguishability without shifts

With (U) in place of the shifts, we get the bound of Theorem 3 again. One point needs care. Condition (U) speaks of fixed challenges, while the real challenges depend on the key and on the earlier leaves. The argument of Lemma 1 bridges the two, and this is why (U) asks for independence from the past.

**Theorem C.1 (WI without shifts).** Assume (PWI), (U) and a universal key. For all $h$, $H$ and $\mathrm{Out}$, each true statement $x$ has a distribution $\mathcal{D}(x)$ with $\mathrm{KL}(\mathrm{Prove}(x,w)\Vert\mathcal{D}(x))\le RN\delta$ for every witness $w$. The advantage in Game WI is at most $\varepsilon=\sqrt{2QRN\delta}$. Both bounds hold even if the records of all attempts are shown.

*Proof.* Fix $\mathsf{nonce}$, and follow the proof of Theorem 3. Its ideal attempt draws each digest from $P_j$, ignoring the leaf, and then draws a salt that fits. The ideal record does not depend on $w$, as before, and the real attempt has divergence $`\sum_j\mathbb{E}\,\mathrm{KL}(P_{j,T,f[j]}\Vert P_j)`$ from the ideal one. Lemma B.3 bounds each term by $\delta$, once we know that $f[j]$ is uniform given $T$ in the real attempt.

So let $j\in J_i$, and fix $T$ and the salts of earlier rounds, all of which are independent of $r$. A value of the past $`(m_{<i},f_{<i})`$ now determines the earlier digests, and hence the challenges $`c_{<i}`$. By the induction of Lemma 1(a), the masks $r$ produce this past in the real attempt exactly when they produce it in the prover fed $`c_{<i}`$. By (U) at $`c_{<i}`$, the leaf $f[j]$ is uniform given that event. ∎

Soundness is as in Proposition 4, provided that the transcript absorbs the key before the first challenge. Decoding is cheap for a verifier that needs only one linear combination $\langle\lambda,f[j]\rangle$, the same for each opened leaf. It computes $T^{\top}\lambda$ once, with $ae$ multiplications, and then spends $e$ more on each leaf to remove the salt.

### Hashing the leaf first

The prover computes $Ts$ for every leaf, and that work grows with the width of the leaf. It can save some by compressing the leaf before masking it. Hiding does not care what is sealed, so any compression will do.

**Corollary C.2 (digest first).** Take an IOP with (PWI). Let $A^{\flat}=\mathbb{K}^{a^{\flat}}$, and let $\upsilon_j:A\to A^{\flat}$ be any functions that depend only on $x$ and $j$. Let the prover append a fresh uniform $k_i\in A^{\flat}$ to $m_i$, and seal $\upsilon_j(f[j])+k_i$. Then Theorem C.1 holds with $A^{\flat}$ in place of $A$.

*Proof.* Sealing $\upsilon_j(f[j])$ changes no clear message, so (PWI) still holds. For an opened leaf $f[j]$ is public, and therefore so is $\upsilon_j(f[j])$. Apply Lemma B.1 and Theorem C.1. ∎

When $\upsilon_j$ replaces most of the leaf by its digest, this is the Halevi–Micali commitment for messages of any length, with a shared key (see Definition 19 of [Unruh](https://eprint.iacr.org/2015/361)). Appendix G counts what it saves.

Proposition 4 no longer applies, since a sealed leaf cannot be decoded to $f[j]$. We only sketch the general repair, for a random oracle. The extractor waits for the first challenge query that shows it the key and the shift, and then decodes each inner digest and looks up its preimage. This should add an error of order $q^2/2^{\sigma}$ for $q$ oracle queries. Extraction from such leaves is proved for two particular formats, in Lemma 13 and Theorem 4 of [the short standalone proof](../short-proofs/standalone-leaf-proof.md) and in Theorem 1 of [the segmented hash proof](../wallets/segmented-hash-proof.md).

### Seeded randomness

A prover without a fast source of true randomness can expand a short seed with a pseudorandom generator (PRG). The bound then gains a term for telling the PRG's output from random.

**Proposition C.3 (seeded randomness).** In Theorem 3(b) with cap $R$, or in Theorem C.1, let each call of $\mathrm{Prove}$ expand all its draws from a fresh seed with a PRG. Then the advantage in Game WI is at most $`\varepsilon+2Q\,\mathrm{Adv}_{\mathrm{prg}}`$, where $`\mathrm{Adv}_{\mathrm{prg}}`$ is the advantage against the PRG of a distinguisher that runs the adversary and $Q$ provers.

*Proof.* For each $b$, replace the $Q$ expansions by uniform strings, one at a time. Each step is a distinguisher that runs the whole game. Then apply the theorem. ∎

The guarantee is now only computational. An unbounded adversary can try every seed on each candidate witness, and it wins unless both can give the proof that it was shown.

The seed should be sized with $Q$ in mind. The key $T$ is public output of the PRG, so if all proofs expand their seeds by the same function, one guess can be tested against all of them. With 256-bit seeds and $Q=2^{40}$, generic search finds one of the seeds in about $2^{216}$ steps, or $2^{108}$ quantum steps with quantum access to a table of the $Q$ keys. At the budgets of profile P1, $2^{128}$ classical or $2^{64}$ quantum queries, it succeeds with probability [about $2^{-88}$](../../code/zero-knowledge/unlinkable-reproofs/figures.py), which is far above $\varepsilon$.

Non-uniform adversaries, such as the circuits of Theorem E.1(c), ask more of the seed, since the distinguisher that runs them is non-uniform too. Against such distinguishers, no PRG with a 256-bit seed does better than about $`\mathrm{Adv}_{\mathrm{prg}}=2^{-128}`$, a generic limit that [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) recall in their Section 1. At $Q=2^{40}$ our bound is then no better than about $2^{-87}$. A longer seed answers both concerns, and it costs the verifier nothing, since no circuit computes the PRG.

### Randomness that repeats

For statistical hiding, private randomness must never repeat, whatever its source. It can be collected ahead of time, but a store of it on disk repeats after a rollback or a cloning, which links two proofs and can expose their witnesses (Section 4). To keep statistical hiding through these events, a prover has to draw it for each proof and hold it only in memory. If it does repeat, hedged attempts (Theorem 8) still hide computationally, up to which inputs repeat.

## Appendix D. Re-proofs with padded messages

A re-proof publishes the point $\rho$ of its deferred claim, and the coordinates of $\rho$ are the challenges of a sumcheck on the children's claims. If they were plain hashes of that sumcheck's transcript, anyone who held the children could recompute $\rho$ and recognize the re-proof.

Section 5 prevents this by adding a pad to what comes out of the hash. The *padded-message variant* adds pads to what goes in. Each message is hashed under a one-time pad, and otherwise the claims reach the hash only through a coset leaf. The hash then sees almost nothing of the children, so its output can show almost nothing of them.

This variant also tests its children differently. Section 5 admits a child by the circuit's own constraints. Here an ordinary verifier checks the child outside the circuit. In the prototype that is much faster (Section 7), but we must assume that the circuit agrees with it.

### The construction

**Objects.** As in Section 5, the public table $`\mu:\{0,1\}^{n'}\to\mathbb{F}`$ holds all matrices of all circuits, and an object for $x$ is $o=(\pi,\rho,y)$. A digest of $\mu$ is a fixed part of $x$, and is the same in the children's statements. A claim gives the value of a weighted sum of the entries of $\mu$, where the weights are the values of a multilinear polynomial with a short description. The deferred claim $y=\tilde{\mu}(\rho)$ is of this form.

The proof's verifier is written as a program $\mathcal{V}'$ that does not read $\mu$, and instead takes the values that it needs as *hints*. It outputs a verdict and a list of claims, all of which are true if the hints are. $\mathrm{Check}(x,o)$ computes the true hints, and accepts if $\mathcal{V}'$ accepts $\pi$ for the statement $(x,\rho,y)$ and $y=\tilde{\mu}(\rho)$.

**Accumulation.** The sumcheck is that of Section 5. A challenge $G_0$ batches $n''$ claims into one. In each round $i\le n'$ the prover gives a message $a_i\in\mathbb{F}^2$, the constant and quadratic coefficients of its polynomial, and receives the challenge $\rho_i$. A final check ties the last polynomial to $y$.

**Padded messages.** The prover draws uniform pads $`\dot{a}_1,\ldots,\dot{a}_{n'}\in\mathbb{F}^2`$. It has to commit to them, or it could wait for a challenge and then explain a padded message as any message it liked. So it hashes the claims and the pads to $a_0=h_0(\text{claims},\text{pads})$, in an abelian group $A'$, and seals $a_0$ as a coset leaf. That is, it draws a universal key $T':V'\to A'$, a uniform shift $k'\in A'$ and a uniform salt $s'\in V'$, and computes

```math
d'=h'(a_0+k'+T's',s')\in\Sigma.
```

For $0\le i\le n'$, challenge $i$ is

```math
G_i(x,T',k',d',a_1+\dot{a}_1,\ldots,a_i+\dot{a}_i),
```

and for $i\ge 1$ this value is $\rho_i$ itself. The functions $h_0$, $h'$ and $G_i$ are arbitrary, but they read only the arguments shown. All these values stay in the witness, except for $(\rho,y)$. Put $\delta'=2^{\sigma}/|V'|$.

**Valid inputs.** Here $\mathcal{R}$ is the base relation, and $\Phi$ is a map from the children's statements and some private data to a new statement, such as the identity or a merge. An input is *valid* for $x$ if it is one of the following:

- a base witness $w$, with $(x,w)\in\mathcal{R}$;
- one or more children $(x_l,o_l)$ that all pass $\mathrm{Check}$, and data $w'$ with $`x=\Phi((x_l)_l,w')`$.

One circuit, with a branch for each case, defines a relation $`\mathcal{R}^{*}`$ on statements $(x,\rho,y)$. Its base branch checks $(x,w)\in\mathcal{R}$. Its step branch has at least one child. It checks $\Phi$, runs $\mathcal{V}'$ on each child, and then runs the padded sumcheck, ending in $(\rho,y)$. The claims for that sumcheck are those that $\mathcal{V}'$ outputs, together with the children's own deferred claims.

$\mathrm{Derive}(x,\text{input})$ computes $\rho$ by the padded sumcheck, which for a base witness it runs on a fixed list of true claims. It sets $y=\tilde{\mu}(\rho)$, computes the honest assignment $W$ of the circuit's wires, and outputs $(\mathrm{Prove}((x,\rho,y),W),\rho,y)$. In place of (S), we assume that the circuit is complete:

- **(C)** For every valid input, and for all pads, $T'$, $k'$ and $s'$, the assignment $W$ satisfies the circuit.

So the copy of $\mathcal{V}'$ inside the circuit must accept whatever the one outside accepts, down to size caps, encodings and non-zero denominators, and an unused slot must never make the circuit fail. Otherwise the maker of a child could mark it by making $\mathrm{Derive}$ fail. Since the circuit computes the hash functions, (C) is a condition on them too. In our code, it is tested rather than proved.

Game UL is played with these inputs. Up to $Q$ times, the adversary submits $x$ and two inputs that are valid for it, made in any way, and receives $\mathrm{Derive}$ on the one that $b$ selects.

### Unlinkability

The next lemma takes the place of Lemma 9. Hiding uses parts (a) and (d), and the other two are for soundness.

**Lemma D.1 (padded messages).**

- (a) If all claims are true, then the honest messages and $y=\tilde{\mu}(\rho)$ pass the final check at every vector of challenges.
- (b) Let the claims and the pads be fixed first, let one claim be false, and let each challenge be uniform given all that precedes it. Then $y\ne\tilde{\mu}(\rho)$ or the final check fails, except with error $(n''-1)/|\mathbb{F}|$ at $G_0$ and $2/|\mathbb{F}|$ at each later challenge.
- (c) Two openings of $(T',k',d')$ to different claims or pads give a collision of $h'$ or $h_0$.
- (d) There is a distribution $\mathsf{A}(x)$ such that the honest prover's $\rho$ has $\mathrm{KL}(\rho\Vert\mathsf{A}(x))\le\delta'$ for every list of claims.

*Proof.* Parts (a) and (b) are the completeness and soundness of the sumcheck, as in Lemma 9(a) and (c). For (c), a preimage $(u',s')$ of $d'$ determines $a_0=u'-k'-T's'$. So two such openings either have different preimages and collide under $h'$, or have the same $a_0$ and collide under $h_0$.

(d) Compare the real run with an ideal one, in which $d'$ is the hash under $h'$ of an independent uniform input. In the real run, given the pads, $a_0+k'$ is uniform and independent of $T'$. So by Lemma B.3, the real $(\text{pads},T',k',d')$ has $\mathrm{KL}\le\delta'$ from the ideal one, and $\rho$ is the same function of this tuple in both runs.

The message $a_i$ is a function of the claims and the earlier challenges, and hence, for fixed claims, of $(T',k',d')$ and the earlier pads. In the ideal run $`\dot{a}_i`$ is independent of all these, so each $`a_i+\dot{a}_i`$ is uniform given everything before it. The arguments of the $G_i$ thus have a distribution that does not depend on the claims. Let $\mathsf{A}(x)$ be the resulting distribution of $\rho$. ∎

With padded challenges, $\rho$ was close to uniform. Here it need not be, since constant $G_i$ give a constant $\rho$. Unlinkability needs only that its distribution be nearly the same for all children.

For soundness, the $G_i$ must absorb $T'$ and $k'$ as well as $d'$. The digest alone binds nothing, because a change of $k'$ opens it to any $a_0$. Even so, the circuit computes the $G_i$, so passing from (b) and (c) to soundness takes the usual random-oracle heuristic for recursion, and we do not prove that step.

**Theorem D.2 (unlinkability with padded messages).** Let the IOP for $`\mathcal{R}^{*}`$ have (PWI) and (U), and compile it as in Appendix A. For all functions $h$, $H$, $\mathrm{Out}$, $h'$, $h_0$ and $G$ for which (C) holds, each $x$ has a distribution $`\mathcal{D}^{*}(x)`$ with

```math
\mathrm{KL}(\mathrm{Derive}(x,\text{input})\Vert\mathcal{D}^{*}(x))\le\delta'+RN\delta
```

for every valid input. The advantage in Game UL is at most $\sqrt{2Q(\delta'+RN\delta)}$. If each attempt draws its own pads, $T'$, $k'$ and $s'$, read $R\delta'$ for $\delta'$.

*Proof.* Let $`\mathcal{D}^{*}(x)`$ draw $\rho\sim\mathsf{A}(x)$, set $y=\tilde{\mu}(\rho)$ and draw $\pi\sim\mathcal{D}(x,\rho,y)$, or take any fixed $\pi$ if that statement has no witness. A valid input gives true claims, so by Lemma D.1(a) and (C) the real $W$ is always a witness of $(x,\rho,\tilde{\mu}(\rho))$. Given $\rho$, the real proof is therefore a mixture of distributions $\mathrm{Prove}((x,\rho,y),W)$. Each is within $RN\delta$ of $\mathcal{D}(x,\rho,y)$ by Theorem C.1, and by convexity so is the mixture. The chain rule adds $\delta'$, from Lemma D.1(d). When each attempt has its own pads, apply this with cap 1 and add over the attempts. The bound for the game follows as in Theorem 3. ∎

The IOP's public input may also be a hash of $(x,\rho,y)$, and the same proof then takes $\mathcal{D}$ at that hash. As in Theorem 10, neither depth nor soundness enters, and a forged child that passes $\mathrm{Check}$ is hidden like any other.

Whatever $x$ shows survives a re-proof. That includes a circuit identifier, a number of children, a height counter, a format tag, or a watermark in a field that the prover chose. So in use, $\Phi$ must also ignore the fields that a child's maker was free to choose.

### Several circuits

Theorem D.2 makes a fresh proof look like a re-proof by putting both branches in one circuit, so each costs as much as the other. But a party that builds up a proof in private does not need every step to hide. It can use cheaper circuits for those steps, and a hiding one at the end.

**Corollary D.3 (several circuits).** Let $x$ contain a type $\mathrm{id}$. Let each type have its own circuit, IOP and map $`\Phi_{\mathrm{id}}`$, and let $\mathrm{Check}$ use the verifier of the type in its statement. Then Theorem D.2 holds for every statement whose type has (PWI), (U) and (C), with that type's $N$. The children may be of any types that $`\Phi_{\mathrm{id}}`$ allows, hiding or not.

*Proof.* The proof of Theorem D.2 uses the children only through (C) and the truth of their claims. It uses Theorem C.1 only for the IOP of the output's type. ∎

So only the last step before a release needs coset leaves and true randomness, provided that nobody else sees the earlier objects or their aborts. That step also hides a child's type, among those that can lead to the same statement.

### Cycles, and a clock that prevents them

Hiding the depth has the same price here as in Proposition 11. The step branch asks only for a child that passes $\mathrm{Check}$. So if a step may keep its statement, a single accepted object for $x$ supplies $`\mathcal{R}^{*}`$-witnesses, even if nobody can find that object and $x$ has no base witness. And since there are only finitely many objects, a chain of re-proofs that can always go on must be able to return to itself.

**Proposition D.4 (cycles).** Let $\Phi$ include the identity, and assume (C). Suppose that the set $`S_x=\{o:\mathrm{Check}(x,o)=1\}`$ of accepted objects is not empty.

- (a) The statement $(x,\rho,\tilde{\mu}(\rho))$ has an $`\mathcal{R}^{*}`$-witness for all $\rho$ outside a set whose probability under $\mathsf{A}(x)$ is at most $\sqrt{\delta'/2}$.
- (b) If $\mathrm{Derive}(x,o)$ lies in $S_x$ with positive probability for each $o\in S_x$, then there is a cycle of objects in $S_x$, each with an $`\mathcal{R}^{*}`$-witness whose only child is the previous one.

*Proof.* Each $o\in S_x$ is a valid input for $x$. (a) By (C), every $\rho$ that $\mathrm{Derive}(x,o)$ can draw comes with a witness. By Lemma D.1(d) and Pinsker's inequality, these $\rho$ have probability at least $1-\sqrt{\delta'/2}$ under $\mathsf{A}(x)$. (b) Draw an edge from $o$ to each $o'\in S_x$ that $\mathrm{Derive}(x,o)$ can output. A finite directed graph with an edge out of every vertex has a cycle. ∎

So soundness for $`\mathcal{R}^{*}`$ does not give a base witness, and an extractor that never fails on one layer may never reach one. [Chakraborty et al.](https://eprint.iacr.org/2025/311) describe this tension between hiding and extraction in their Section 1. A public counter in the statement makes extraction end, at the price that a re-proof changes the statement.

**Proposition D.5 (public clock).** Let $x$ contain an integer $\vartheta\ge 0$ that $\mathcal{R}$ ignores, and let $\Phi$ require $`\vartheta_l<\vartheta`$ for each child.

- (a) Theorem D.2 holds as stated.
- (b) Let $\mathrm{Ext}$ be any partial map from objects to $`\mathcal{R}^{*}`$-witnesses of their statements. Start at an object with value $\vartheta$, and repeatedly apply $\mathrm{Ext}$ and move to a child. Every such path ends within $\vartheta$ moves, at a base witness or at an object where $\mathrm{Ext}$ is undefined.

*Proof.* (a) Theorem D.2 holds for every $\Phi$. (b) The value is a non-negative integer, and it falls at each move. ∎

If the counter counted steps, it would show the depth. So an honest party sets $\vartheta$ from public data alone, such as the block height times a small constant, plus a fixed level for its role, and it refuses inputs with $\vartheta_l\ge\vartheta$. Validators reject values above the current clock, which then bounds the depth. The circuit would pay one comparison per child.

The clock costs some privacy. The time of the last re-proof is public, and Game UL compares only inputs that are re-proved at one $\vartheta$. An input that is dated in the future, or at the top level of the current block, must wait, and its maker may observe the wait.

A union bound over one extraction per step still loses a factor equal to the number of steps. For a chain that factor is at most $\vartheta+1$, and a clock that counts 75 s blocks passes $2^{20}$ within 2.5 years, or sooner by the constant that multiplies the height. Appendix G gives the price of 20 more bits per round. With merges there can be many more steps than that, since the clock bounds only the depth. Levels for roles without the block height would keep the depth small, but would allow only a bounded number of re-proofs.

**Without a clock (sketch).** Cycles may exist and yet be hard to find. Chakraborty et al. replace the counter by a tag that each step hashes onward, and our point $\rho$ can play a similar part. If $h_0$ binds each child's point $\rho_l$, then $\rho_l\to a_0\to d'\to\rho$ is a link in a randomized hash chain. Model $h_0$, $h'$ and the $G_i$ as random oracles, to which all parties together have so far made $q$ queries. A cycle, or a chain longer than $q$, should then turn up with probability about $q^2/2^{\sigma}$. For a concrete hash this is a non-falsifiable assumption, and it bounds the depth only by $q$. Our code for this variant has no clock, and relies on that assumption for extraction to end.

## Appendix E. Zero knowledge from a second preimage

Theorems C.1 and D.2 compare witnesses of one statement, so by themselves they do not hide which note was spent. Section 5 answers this with a simulation trapdoor in the application block. Here we build the same trapdoor into any relation $\mathcal{R}$, so that it also serves a proof without recursion. In a game that never feeds its proofs back in, privacy then reduces to that of the statements alone, against non-uniform adversaries.

### The construction

As in Section 5, let $`h'':\{0,1\}^{\Lambda}\to\Sigma`$ be any function, with $\Lambda\ge\sigma+256$, and let $\omega$ be a public uniform string that is independent of it. The trapdoor is a *second preimage*, an $\omega'\ne\omega$ with $h''(\omega')=h''(\omega)$.

The circuit always checks $\mathcal{R}$, but it does so on a private statement $x^{\circ}$. All that the trapdoor does is to free $x^{\circ}$ from equaling the public $x$. That is, $(x^{\circ},w,\omega')$ is a witness of $x$ in the relation $`\mathcal{R}_{\omega}^{+}`$ if $(x^{\circ},w)\in\mathcal{R}$, and either $x=x^{\circ}$ or $\omega'$ is a second preimage.

The honest prover takes $x^{\circ}=x$. The simulator is given $\omega'$ as advice. It fixes one known pair $(x^{\dagger},w^{\dagger})\in\mathcal{R}$, and uses that pair for every statement:

```math
\mathrm{Sim}_{\omega'}(x)=\mathrm{Prove}\big(x,(x^{\dagger},w^{\dagger},\omega')\big).
```

In characteristic 2, the circuit needs a bit $\beta$ that selects the trapdoor, a vector $\zeta$ of advice, and the constraints

```math
(1+\beta)(x+x^{\circ})=0,\qquad\beta\big(h''(\omega')+h''(\omega)\big)=0,\qquad\beta\big(\langle\omega'+\omega,\zeta\rangle+1\big)=0.
```

When $\beta=1$, the last can be met exactly if $\omega'\ne\omega$. With statements and digests of 4 words and an $\omega$ of 12, the branch takes one hash call and $4+4+12+1=21$ multiplications of words.

For recursion, take $`\mathcal{R}_{\omega}^{+}`$ as the base relation of Appendix D, and read $\mathrm{Derive}$ for $\mathrm{Prove}$. The branch may also override the output of a step, which changes nothing in parts (a) and (b) below. With the clock of Proposition D.5, the circuit must still compare each $`\vartheta_l`$ with the public $\vartheta$.

**Game ZK.** The adversary is given $\omega$, and submits up to $Q$ pairs $(x,w)\in\mathcal{R}$, or under recursion statements with valid inputs. It receives honest proofs if $b=0$, and $`\mathrm{Sim}_{\omega'}(x)`$ if $b=1$. Here $\omega'$ is any fixed second preimage of $\omega$, when one exists.

**Theorem E.1 (zero knowledge).** For every $\omega$, assume the hypotheses of Theorem C.1 for $`\mathcal{R}_{\omega}^{+}`$, or under recursion those of Theorem D.2. Let $\varepsilon$ be that theorem's bound on the advantage.

- (a) For every $h''$, the string $\omega$ has a second preimage, except with probability $2^{\sigma-\Lambda}$.
- (b) Every adversary has advantage at most $\varepsilon+2^{\sigma-\Lambda}$ in Game ZK.
- (c) Take two challengers, each of which interacts with an adversary, and up to $Q$ times produces a pair $(x,w)\in\mathcal{R}$ and reveals $x$. Neither ever reads the proofs that are shown. Let $S_P$ be the prover's size as a circuit. Suppose that for each $\omega$, no circuit of size $S+QS_P$, even one that depends on $\omega$, tells the challengers apart with advantage above $\varepsilon'$. Then an adversary of size $S$ that also receives the honest proofs has advantage at most $\varepsilon'+2\varepsilon+2^{\sigma-\Lambda}$.
- (d) Let an extractor return an $`\mathcal{R}_{\omega}^{+}`$-witness for a prover's accepted output, except with probability $\kappa$. Then it returns an $\mathcal{R}$-witness for $x$, except with probability $`\kappa+\mathrm{Adv}_{\mathrm{spr}}`$. Here $`\mathrm{Adv}_{\mathrm{spr}}`$ is the probability that the prover and the extractor together find a second preimage of $\omega$.

*Proof.* (a) As in Theorem 12, at most $2^{\sigma}$ strings have no second preimage. (b) Fix an $\omega$ that has one. The honest prover and the simulator both hold witnesses of $x$, so this is Game WI, or Game UL.

(c) Fix such an $\omega$. Either challenger plays Game ZK together with the adversary, so replacing honest proofs by simulated ones costs $\varepsilon$ on each side. The adversary with $`\mathrm{Sim}_{\omega'}`$ attached is a randomized circuit of size $S+QS_P$ that needs only the statements, so the hypothesis applies to it. Average over $\omega$.

(d) The extracted witness has $x^{\circ}=x$, or holds a second preimage. ∎

### Using the theorem

**Privacy.** The reduction in (c) has the trapdoor built in, so it suits arguments that hold against non-uniform adversaries. One is the step that replaces a nullifier by a random string. For a pseudorandom function made from a random oracle and a 256-bit key, [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) bound the advantage by about $\sqrt{S_a(T_q+q_v)/2^{256}}$, for a classical adversary with $S_a$ bits of advice, $T_q$ oracle queries and $q_v$ revealed values.

Two kinds of challenger fall outside (c). One reuses the proofs that it shows, as recursion does. It needs the form of Theorem 12(c), whose hypothesis must hold even when the simulator supplies the proofs. That part holds here with the same proof, and with the bound of Theorem D.2 for $`\varepsilon^{*}`$. The other keeps its secret only as long as the adversary's proofs are sound. For it the hypothesis is false, since a circuit that holds $\omega'$ proves every $x$.

**Soundness.** For the same reason, (d) is meaningful only for provers whose advice is independent of $\omega$, and it matters where $\omega$ comes from. At $\sigma=256$, generic search for a second preimage takes $2^{256}$ queries, or $2^{128}$ quantum ones. Someone who could choose $\omega$ would need only a collision, at $2^{128}$ queries or $2^{85}$ quantum ones. A fixed constant, such as digits of pi, leaves little to choose, but privacy then assumes that this particular string has a second preimage.

Part (d) also takes an extractor as given, and whether one exists in the plain model is open. Falsifiable assumptions face the barrier of Pass that we met in Section 5, though [Abe and Fehr](https://eprint.iacr.org/2006/423) get perfect zero knowledge with adaptive soundness from a knowledge assumption. For the IOP of Appendix F, given its round-by-round errors, there is an extractor for one layer if the proof's hash is a random oracle and $h''$ is a separate, concrete function. This follows from our Proposition 4, and from Theorem 2 of [the hiding binary-field IOP](hiding-binary-iop.md) when the hash calls carry *tweaks*, or domain separators, as they do there. In our code, $h''$ is the proof's own compression function under another tweak, and the circuit computes it. So with the branch, even one layer rests on the random-oracle heuristic.

## Appendix F. The prototype's protocol

Both variants of the prototype run one IOP over binary fields. We specify it here, and prove that it has (PWI) and (U), on paper and [in Lean](../../lean/zero-knowledge/unlinkable-reproofs/). For its soundness, see Theorem 1 of [the hiding binary-field IOP](hiding-binary-iop.md), which uses the correlated agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) within the Johnson radius.

Without its masks, the protocol follows the outline of Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329). The witness is a table of 64-bit words. The prover encodes each row with a Reed–Solomon code, and seals each column of the result as a leaf. A series of sumchecks reduces all the constraints to one inner product with a random combination of the rows. The prover sends that combination, and the verifier compares it with a few opened leaves.

Three things could leak: the opened leaves, the combination, and the messages of the sumchecks. To hide the leaves, each row gets spare random entries, as in Section 6. To hide the combination, the prover seals one more row $G$, which is wholly random, and mixes it in. And to hide the messages, it uses some entries of $G$ as one-time pads.

The verifier never removes these pads. If the prover sends $g+G[100]$ in place of $g$, the verifier knows only that $g$ is the sent value plus $G[100]$. But a sumcheck's verifier is linear in the messages, so it can carry that expression along unevaluated. At the end it has one linear claim about the sealed rows, which tests the pads and the witness together.

### The code and the relation

Apart from $x$, $N$, $t$, $f[j]$, $H$, $\mathrm{Out}$ and $\mathrm{Good}$, the symbols of this appendix are local to it.

**Fields.** Words lie in $`K=\mathrm{GF}(2^{64})=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$. Bit $i$ of a word $\omega$, written $`\omega_{(i)}`$, is its coefficient of $X^i$. Challenges lie in the cubic extension $F=\mathrm{GF}(2^{192})$, which we also read as $K^3$. Put $\mathrm{eq}(r,z)=\prod_i(1+r_i+z_i)$. A tilde marks a multilinear extension, and $\circ$ is the entrywise product.

**The code.** Let $s_0(Y)=Y$ and $`s_{i+1}=s_i^2+s_i`$. For an integer $p$ with binary digits $p_i$, put $\chi_p=\prod_is_i^{p_i}$, so that $\chi_p$ has degree $p$ and $\chi_0=1$. For distinct points $`\omega_0,\ldots,\omega_{N-1}\in K`$, a vector $f$ is encoded as

```math
\mathrm{Enc}(f)[j]=\sum_pf[p]\chi_p(\omega_j).
```

The $N$ indices $j$ are cut into $t\le 64$ equal *strata*, and the verifier will open one leaf in each. We also need the set $D\subset K$ of the 64 roots of $s_6$, which is the span of the first six elements of a Cantor basis.

**The table.** There are $2^{\nu}$ blocks of 256 words, and in the prototype a block holds one hash call. For some $3\le k\le 8$, the top $k$ bits of a word's index in its block give its *row* $q$. The low bits and the block give its *position*, $p=2^{8-k}\cdot\text{block}+\text{low}$. The table is $W[q,p]\in K$, and it is zero in the rows $q\ge n_r$.

The first 256 positions are kept for masks, and we call them the *zone*. The witness is $W$ off the zone. The zone is split into $I_q=[0,64)$, $I_m=[64,96)$, the single position $`p^{*}=96`$, and $I_p=[97,256)$. We also fix one row $`q^{*}<n_r`$.

**The relation.** Let $`z_{\beta}\in\mathbb{F}_2^{2^{14}}`$ be the bits of block $\beta$, or zero for a block in the zone. The table $W$ is *valid* for $x=(x_0=1,x_1,\ldots,x_7)$ if it meets three kinds of constraint.

- Every block has $`\mathsf{A}z_{\beta}\circ\mathsf{B}z_{\beta}=\mathsf{C}z_{\beta}`$, for fixed square matrices $\mathsf{A}$, $\mathsf{B}$ and $\mathsf{C}$ over $`\mathbb{F}_2`$. These are the *bit constraints*.
- For $l=1,\ldots,n_l$ we have $a_l\circ b_l=c_l$ and $L_l=0$, where $a_l,b_l,c_l,L_l\in F^{2^{\nu+2}}$ are fixed $F$-linear functions of $W$ off the zone. We call each such batch of constraints a *lane*. The lanes do the field arithmetic, and wire the blocks together.
- Eight fixed words $W_j^{\mathrm{pub}}$ off the zone equal the $x_j$.

### Masks and pads

The masks are the zone of $W$ in the rows below $n_r$, and a vector $G$ over $F$ with an entry at every position. All are uniform and independent, and each part has one job.

| Masks | What they hide |
|-|-|
| $G$ on $I_p$ | The messages of the sumchecks |
| $W$ on $I_m$ | The 64 sums that are sent in step 7 |
| $W$ at $`p^{*}`$ | An inner product that steps 9 and 10 reveal |
| $G$ off $I_p$ | The combination of rows, off $I_p$ |
| $W$ on $I_p$ | The pads, which the combination would otherwise show |
| $W$ on $I_q$ | The opened leaves |

A *pad* is an entry $G[p]$ with $p\in I_p$, and each is used once. To send a value *padded* is to send it plus a new pad, and the verifier treats the sent value plus that pad as the message. Its running claim is therefore a formal expression

```math
\Gamma=\theta+\langle G,\Xi\rangle+\langle W,\Omega\rangle,
```

of which it knows the constant $\theta\in F$ and the weights $\Xi$ and $\Omega$.

### The steps

The first three steps reduce all the product constraints to a claim at one random point. Step 1 does the work of six sumcheck rounds in one message, by the univariate skip of [Gruen](https://eprint.iacr.org/2024/108).

**Step 0.** The prover seals the leaves

```math
f[j]=\big((\mathrm{Enc}(W[q,\cdot])[j])_{q<n_r},\ \mathrm{Enc}(G)[j]\big)\in K^{n_r+3}.
```

The challenge is $\varrho$. Set $r_i=X^{2^i}/(1+X^{2^i})$ for $`i<6`$, $`r_{6+i}=\varrho^{2^i}`$ for $`i<\nu+2`$, and $\mu_0=\varrho^{2^{\nu+2}}$.

**Step 1.** Index the bit constraints by $`(\iota,\xi)\in D\times\{0,1\}^{\nu+8}`$, where $\iota$ and the first eight bits of $\xi$ pick a row of the matrices, and the other bits pick the block. Let $a(Y,\xi)$ interpolate $\mathsf{A}z$ over $D$, and define $b$ and $c$ likewise from $\mathsf{B}z$ and $\mathsf{C}z$. Put

```math
\Pi(Y)=\sum_{\xi}\mathrm{eq}(r,\xi)(ab+c)(Y,\xi).
```

The prover sends the 63 coefficients of $\Pi/s_6$, padded. The challenge is $\zeta$. Set $\Gamma=s_6(\zeta)(\Pi/s_6)(\zeta)$.

**Step 2.** Put $a_0=a(\zeta,\cdot)$, and likewise $b_0$ and $c_0$. Let

```math
\Psi=\sum_{l=0}^{n_l}\mu_0^l(\tilde{a}_l\tilde{b}_l+\tilde{c}_l),
```

where the lanes read only the variables $6,7,\ldots$. For $i=0,\ldots,\nu+7$, the prover computes

```math
g_0+g_1Y+g_2Y^2=\sum_{\xi''}\mathrm{eq}(r_{>i},\xi'')\Psi(\xi_{<i},Y,\xi''),
```

and sends $(g_1,g_2)$, padded. The challenge is $\xi_i$. Add $(r_i+\xi_i)g_1+(r_i+\xi_i^2)g_2$ to $\Gamma$.

From here on, $\xi$ is the vector of these challenges, and $a_l$, $b_l$ and $c_l$ denote values at $\xi$. The claim is $\Gamma=\sum_l\mu_0^l(a_lb_l+c_l)$. It multiplies hidden values, so the verifier cannot carry it as a linear expression. In the next two steps the prover sends masked factors, which the verifier multiplies itself. The cross terms of that product go first, before the prover learns how the masks will be scaled.

**Step 3.** The prover takes pads $`\dot{a}_l`$ and $`\dot{b}_l`$ for $0\le l\le n_l$. It sends $`\phi_1=\sum_l\mu_0^l(a_l\dot{b}_l+b_l\dot{a}_l)`$ and $`\phi_2=\sum_l\mu_0^l\dot{a}_l\dot{b}_l`$, padded. The challenge is $\lambda_1$.

**Step 4.** The prover sends $`\hat{a}_l=a_l+\lambda_1\dot{a}_l`$ and $`\hat{b}_l=b_l+\lambda_1\dot{b}_l`$. The challenge is $\alpha$. Add up the following equations, each with its own coefficient from $1,\alpha,\alpha^2,\ldots$:

- $`\Gamma+\sum_l\mu_0^lc_l+\lambda_1\phi_1+\lambda_1^2\phi_2=\sum_l\mu_0^l\hat{a}_l\hat{b}_l`$, with coefficient 1;
- the definitions of $`\hat{a}_0`$ and $`\hat{b}_0`$, with coefficients $\alpha$ and $\alpha^2$;
- the definitions of the other $`\hat{a}_l`$ and $`\hat{b}_l`$;
- $`\tilde{L}_l(\xi_{\ge 6})=0`$ for each lane;
- $`\sum_j\mathrm{eq}(\xi_{<3},j)(W_j^{\mathrm{pub}}+x_j)=0`$.

The only terms of the sum that read single bits of $W$ are $c_0+\alpha a_0+\alpha^2b_0$. Solve for them, and call the other side $\Gamma$. These terms equal $\sum_yM(y)\bar{z}(y)$, where $`\bar{z}=\sum_{\beta}\mathrm{eq}(\xi_{\ge 8},\beta)z_{\beta}`$ and $M$ is a combination of the rows of $\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C}$. The weight of a row is the Lagrange coefficient of its $\iota$ at $\zeta$, times $`\mathrm{eq}(\xi_{<8},\cdot)`$ at its other eight bits.

The claim is now linear in the bits of the witness, but the sealed table holds words. Step 5 reduces it to 64 sums, one for each bit of a word. Steps 6 and 7 turn these into a claim about words, by a form of the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). The verifier must raise the sums to powers, so they too are sent under scaled masks.

**Step 5.** Run fourteen sumcheck rounds on $\tilde{M}\widetilde{\bar{z}}$, taking first the low bits of a word's index, then the bits of its row, and then the six variables that index a bit in the word. In round $i$ the prover sends the coefficients $(g_0,g_2)$ of its polynomial, padded. The challenge is $`r'_i`$. Replace $\Gamma$ by $`g_0+r'_i(\Gamma+g_2)+(r'_i)^2g_2`$.

At the end, put $v_1=\tilde{M}(r')$, $`\epsilon_i=\mathrm{eq}(r'_{8..13},i)`$, $`u^{\mathrm{row}}=r'_{8-k..7}`$ and $`u^{\mathrm{pos}}=(r'_{<8-k},\xi_{\ge 8})`$. The claim is $\Gamma=v_1\langle\epsilon,\varsigma\rangle$, for the 64 sums

```math
\varsigma_i=\sum_{q,\,p\ge 256}\mathrm{eq}(u^{\mathrm{row}},q)\,\mathrm{eq}(u^{\mathrm{pos}},p)W[q,p]_{(i)}.
```

**Step 6.** For $p\in I_m$, define the weights $`\varpi(q,p)=\mathrm{eq}(u^{\mathrm{row}},q)\,\mathrm{eq}(u_{<5}^{\mathrm{pos}},p-64)`$, and put $`o_i=\sum\varpi(q,p)W[q,p]_{(i)}`$. The prover sends $`\phi_3=\langle\epsilon,o\rangle+W[q^{*},p^{*}]`$, padded. The challenge is $\lambda_2$.

**Step 7.** The prover sends $\varsigma'=\varsigma+\lambda_2o\in F^{64}$. The challenge is $(\sigma',\sigma'')$. Put $\sigma_j=\sigma'$ for $`j<32`$, and $\sigma_j=\sigma''$ otherwise. Let $\mathrm{wt}(q,p)$ be the weight in $\varsigma_i$ off the zone, $\lambda_2\varpi$ on $I_m$, and 0 elsewhere. Add the two equations

```math
v_1\big(\langle\epsilon,\varsigma'\rangle+\lambda_2(\phi_3+W[q^{*},p^{*}])\big)=\Gamma,
```

```math
\sum_{j<64}\sigma_j^{2^j}\sum_iX^i(\varsigma'_i)^{2^j}=\Big\langle W,\sum_j(\sigma_j\mathrm{wt})^{2^j}\Big\rangle,
```

and collect terms as $\langle W,\Omega\rangle=\theta+\langle G,\Xi\rangle$.

This is one linear claim about the sealed rows. The last three steps combine the rows into one vector, and open it.

**Step 8.** Starting from $\Gamma=\theta+\langle G,\Xi\rangle$, run $k$ padded rounds as in step 5 on $`\sum_p\tilde{W}[\cdot,p]\,\tilde{\Omega}[\cdot,p]`$, over the variables of the row, with challenges $r''$. Put $f_W=\sum_q\mathrm{eq}(r'',q)W[q,\cdot]$ and $\Omega'=\sum_q\mathrm{eq}(r'',q)\Omega[q,\cdot]$. With $\theta$ and $\Xi$ as updated, the claim is

```math
\langle f_W,\Omega'\rangle=\theta+\langle G,\Xi\rangle.
```

**Step 9.** The prover sends the cross terms $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$. The challenge is $\lambda_3$. Put $f_1=f_W+\lambda_3G$ and $\Omega_1=\lambda_3\Omega'+\Xi$.

**Step 10.** The prover sends $f_1$ in the clear. The challenge is one index in each stratum, $j_1,\ldots,j_t$, and the prover opens those leaves. The verifier checks that $\langle f_1,\Omega_1\rangle=e_0+\lambda_3\theta+\lambda_3^2e_2$, and that each opened leaf, combined as the rows were, gives the matching entry of $\mathrm{Enc}(f_1)$.

The vector $f_1$ is long, so the prototype does not really send it. It proves the two checks with a deterministic proof that encodes $f_1$ again, under unsalted Merkle trees. All of that is a function of $f_1$ and the transcript, so it is part of $H$ and $\mathrm{Out}$, and for hiding we may treat $f_1$ as sent.

The steps use $63+2(\nu+8)+(4+2n_l)+28+1+2k$ pads, of the 159 in $I_p$, so the protocol needs $\nu+n_l+k\le 23$. For $k=6$ and $n_l=2$, the count is 150 at $\nu=11$ and 152 at $\nu=12$.

The prototype uses two small extensions, and the proofs below cover both.

- A *dot-product lane* checks sums of eight products. Its tables $a_l$, $b_l$ and $c_l$ have $2^{\nu+5}$ entries, indexed by $(i,\xi')$ with $`i\in\{0,1\}^3`$, and it reads the variables $3,4,\ldots$. For each $\xi'$ it requires $`\sum_i\mathrm{eq}(r_{3..5},i)(a_lb_l+c_l)(i,\xi')=0`$, in which the weights are constants. It counts as a lane everywhere, with $\xi_{\ge 3}$ in place of $\xi_{\ge 6}$ for these tables, and with $L_l=0$.
- A *partial cube* leaves the last blocks unused. Fix a bound $`p_{\mathrm{max}}\ge 256`$ that is a multiple of $2^{8-k}$, and let $W$ and $G$ be zero at positions $`p\ge p_{\mathrm{max}}`$. Blocks past the bound are zero, so they satisfy the bit constraints. Below, positions then mean those below $`p_{\mathrm{max}}`$.

### Why it hides

A mask stops working if a challenge scales it by zero, or confines it to a subspace. The predicate $\mathrm{Good}$ excludes these cases, and it depends only on the challenges. It asks that:

- $\lambda_1$, $\lambda_2$, $\lambda_3$, $v_1$ and $`\mathrm{eq}(r'',q^{*})`$ are non-zero;
- the weights $\varpi(q,p)$ with $`q<n_r`$ span $F$ over $`\mathbb{F}_2`$;
- the weights $\mathrm{eq}(r'',q)$ with $`q<n_r`$ span $F$ over $K$.

If $n_r\ge 16$ and $\mathsf{A}$, $\mathsf{B}$ and $\mathsf{C}$ are not all zero, uniform challenges fail it with probability below $2^{-184}$, by Lemma 7 of [the hiding binary-field IOP](hiding-binary-iop.md). That figure matters only for completeness. Any further abort that reads only challenges is part of $\mathrm{Out}$.

We first need to know that the final claim is true, and which masks it reads.

**Lemma F.1 (completeness and supports).** For a valid $W$, all masks and all challenges, the claim of step 8 holds. The weights $\Omega$, $\Omega'$ and $\Xi$ depend only on the challenges, and $\theta$ only on $x$, the challenges and the sent values. $\Xi$ is supported on $I_p$, $\Omega$ vanishes on $I_q\cup I_p$ in every row, and $`\Omega'[p^{*}]=v_1\lambda_2\mathrm{eq}(r'',q^{*})`$.

*Proof.* $\Pi$ has degree at most 126 and vanishes on $D$, so step 1 is defined and gives $\Gamma=\Pi(\zeta)$. A lane's term in $\Psi$ vanishes on the cube, or for a dot-product lane sums to zero under the weights $\mathrm{eq}(r,\cdot)$. So $`\Gamma=\sum_{\xi}\mathrm{eq}(r,\xi)\Psi(\xi)`$, summed over the cube. In round $i$ of step 2, the polynomial $g$ has $\Gamma=(1+r_i)g(0)+r_ig(1)=g_0+r_i(g_1+g_2)$. The update therefore gives $g(\xi_i)$, and finally $\Gamma=\Psi(\xi)$.

Expanding $`\hat{a}_l\hat{b}_l`$ gives the first equation of step 4, and the others hold by definition or by validity. In each round of steps 5 and 8, $\Gamma=g(0)+g(1)=g_1+g_2$, so the update gives $g$ at the challenge. Step 5 thus ends with $\Gamma=v_1\langle\epsilon,\varsigma\rangle$.

In the first equation of step 7, the two copies of $\lambda_2\langle\epsilon,o\rangle$ cancel, and so do those of $`W[q^{*},p^{*}]`$. For the second, $`\varsigma'_i=\sum\mathrm{wt}\cdot W_{(i)}`$. Squaring is additive and fixes bits, so $`(\varsigma'_i)^{2^j}=\sum\mathrm{wt}^{2^j}\cdot W_{(i)}`$, and $`\sum_iX^iW_{(i)}=W`$ puts the words back together.

Every update multiplies pads and words of $W$ by functions of the challenges. The only products of messages, $`\hat{a}_l\hat{b}_l`$ and $`(\varsigma'_i)^{2^j}`$, are products of sent values. Finally, $\Omega$ is the sum of three parts: terms from the lanes and the public words, which lie off the zone; the last sum of step 7, which is zero where $\mathrm{wt}$ is; and $v_1\lambda_2$ at $`(q^{*},p^{*})`$. ∎

**Theorem F.2 (the protocol hides).** The protocol has (U) and (PWI).

*Proof.* All leaves are sealed in the first round. Since $\chi_0=1$, the leaf $f[j]$ is the uniform vector $`((W[q,0])_q,G[0])`$ plus terms that are independent of it. This gives (U).

For (PWI), fix a good vector of challenges. We list some outputs of the prover, and cut both them and the masks into seven ordered blocks, so that the map between them is block triangular. That is, output block $i$ depends only on the mask blocks up to $i$, and once the earlier ones are fixed, it is a constant plus a surjective additive function of mask block $i$. By induction on $i$, the outputs are then jointly uniform.

1. The masks $W$ on $I_m$ give the output $\varsigma'$. Its entry $i$ reads only bit $i$ of these words, with weights $\lambda_2\varpi$ that span $F$ over $`\mathbb{F}_2`$.
2. The masks $`W[\cdot,p^{*}]`$ give $\phi=\langle f_W,\Omega'\rangle$, which is not sent but stands in for $e_2$. By Lemma F.1, it is $`\Omega'[p^{*}]f_W[p^{*}]`$ plus terms in the witness and block 1, with $`\Omega'[p^{*}]\ne 0`$. And $`f_W[p^{*}]`$ ranges over $F$, since the weights $\mathrm{eq}(r'',q)$ span $F$ over $K$.
3. The pads $`\dot{a}_l`$ and $`\dot{b}_l`$ give $`\hat{a}_l`$ and $`\hat{b}_l`$, since $\lambda_1\ne 0$.
4. The rest of $G$ on $I_p$ gives all the padded values, each of which has its own pad. Under the pads, the values of steps 1, 2 and 5 read only the witness. Those of step 3 also read block 3. Those of steps 6 and 8 read only the witness and blocks 1 and 2, because $\Omega$ vanishes on $I_q\cup I_p$.
5. The masks $W$ on $I_p$ give $f_1$ on $I_p$, by the span over $K$ at each position.
6. The masks $W$ on $I_q$ give the first $n_r$ entries of each opened leaf. The $\chi_p$ with $`p<64`$ are a basis of the polynomials of degree below 64 over $K$, and the $t\le 64$ points are distinct, so each row maps onto $K^t$.
7. The masks $G$ off $I_p$ give $f_1$ off $I_p$, since $\lambda_3\ne 0$.

The remaining messages are functions of these outputs, $x$ and the challenges. First, $e_2=(\langle f_1,\Omega'\rangle+\phi)/\lambda_3$. Next, expanding $\langle f_W+\lambda_3G,\lambda_3\Omega'+\Xi\rangle$ and using Lemma F.1 gives $e_0=\langle f_1,\Omega_1\rangle+\lambda_3\theta+\lambda_3^2e_2$. And the entry of an opened leaf $f[j]$ that encodes $G$ is $`(\mathrm{Enc}(f_1)[j]+\sum_q\mathrm{eq}(r'',q)f[j]_q)/\lambda_3`$. So the view is a function of a uniform tuple, and that function does not depend on the witness. ∎

## Appendix G. Parameters and costs

On seeded randomness, [the padded-message variant](../../code/zero-knowledge/statistical-unlinkability/) re-proves one object or merges two in 0.38 to 0.41 s. The result takes 109 kB, and is checked in 7 ms. On true randomness with independent salts the step takes 2.5 s, most of it spent waiting for the random source.

These figures are for a toy application. A base statement is one hash call, a step may follow a hidden Merkle path of 20 nodes, and a merge hashes its two statements together. So a statement shows its tree of merges. [The times](../../code/zero-knowledge/statistical-unlinkability/prototype/bench.out) are medians of nine runs on one core of a 2.9 GHz Xeon 8375C, and [the counts and sizes](../../code/zero-knowledge/statistical-unlinkability/prototype/counts.out) are exact.

### Shapes and bounds

A *shape* is a choice of the parameters of Appendix F. Ours meet [profile P1](../../conventions.md#security-bounds), with 256-bit digests and at least 128 bits per round. They have $k=6$, one ordinary lane and one dot-product lane. In step 4, the coefficients are $\alpha^3$, $\alpha^4$ and $\alpha^5$ for $`\hat{a}_1`$, $`\hat{b}_1`$ and $L_1$, then $\alpha^6$ and $\alpha^7$ for $`\hat{a}_2`$ and $`\hat{b}_2`$, and $\alpha^8$ for the public words. Those that hide have $\mathbb{K}=K$, leaves of $a=n_r+3$ words, a Hankel key, and salts of $e=9$ words, or 576 bits. A hash call compresses 96 bytes to 32.

The two main shapes both have $n_r=51$, $t=56$ and a partial cube. The *two-slot* shape has $\nu=12$, $N=56\cdot 2^{12}$ and room for 3,775 hash calls. The *one-slot* shape has $\nu=11$, $N=56\cdot 2^{11}$ and room for 1,855.

The leaf that seals the pads has a Hankel key and a salt of the same length, and is drawn afresh in each attempt. So, given (C) and true randomness, Theorem D.2 bounds the advantage by $\sqrt{2QR(N+1)\delta}$. [We compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) its $\log_2$ as follows, to one decimal. The code has $R=4$.

| Shape | Salt bits | $R=1$, $Q=1$ | $R=4$, $Q=1$ | $R=4$, $Q=2^{40}$ |
|-|-|-|-|-|
| Two-slot | 576 | −150.6 | −149.6 | −129.6 |
| One-slot | 576 | −151.1 | −150.1 | −130.1 |
| Two-slot, if salts were one word shorter | 512 | −118.6 | −117.6 | −97.6 |

### One circuit

Each circuit below verifies its own objects, as in Theorem D.2. The times are on seeded randomness, and include generating the witness and checking the inputs and the output. The length of an object varies a little with its challenges, and the table gives the mean.

| Shape | Hash calls | Time | Object |
|-|-|-|-|
| Two-slot, with one child or two | 3,763 | 380 to 414 ms | 109.1 kB |
| Two slots, tuned for size | 3,501 | 460 ms | 100.0 kB |
| Two slots, at 148 bits per round | 3,993 | 539 to 554 ms | 114.6 kB |
| One-slot | 1,845 | 154 ms | 98.9 kB |
| One slot, tuned for size | 1,592 | 219 ms | 87.9 kB |

The two-slot circuit is almost all verifier. $\mathrm{Check}$ makes 1,823 hash calls for one child, against 34 for padding and one for the trapdoor. Outside the circuit it also evaluates $\tilde{\mu}$, in time linear in the circuit's size. The prover uses 157 MB, and an object takes at most 111.8 kB. The circuits with one slot are more than twice as fast, but they can neither merge nor accept a merged object.

The shape at 148 bits pays the round errors in Appendix D's union bound over a chain of $2^{20}$ steps. It does not pay for hash collisions, whose term that bound also multiplies by the number of steps. See reading (ii) in Section F of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md).

A last step with one child can compress an object to a final proof. It turns the two-slot object into 67.7 kB in 376 ms, and the 87.9 kB object into 64.1 kB in 343 ms. The two proofs are checked in 8 and 7 ms, which includes evaluating $\tilde{\mu}$. Both are about four times [the 17.7 kB](../../code/shared/tachyon-sizes/) of Tachyon's compressed proof of a merged block, and about ten times the 6.2 kB compressed proof of one wallet's payment.

This last step does not hide: its shape has no masks, pads or salts. Its output is a function of its child and of public data, so it shows no more than the child does, but anyone who holds the child can recognize it. For an unlinkable release the child must be a fresh re-proof that is kept private. On seeded randomness the two steps then take [about 0.76 to 0.79 s](../../code/zero-knowledge/unlinkable-reproofs/figures.py) for the first final proof, and 0.56 s for the second.

### Several circuits

The costs of a circuit's branches add up, and the two-slot shape leaves only 36 hash calls for the application: the toy's 24, and 12 to spare. So a real spend would have its own circuit, as in Corollary D.3. Before its release it would pass through a *wrap*, a hiding step of the one-slot shape that also hides its child's type. Unlinkability then compares a wrapped fresh proof with a wrapped re-proof of the same statement.

Merges then need not hide, and one that does not takes 292 ms. But a wrap verifies children of only one shape, so a merged object must first be converted to that shape. The conversion takes 1,851 hash calls and 170 ms, and the wrap takes 1,850 calls and 163 ms. Together they add 333 ms to the merge, and give an object of 98.9 kB that is checked in 9 ms. A slightly larger wrap, which also accepts two application circuits of 920 and 1,910 calls, takes 172 ms and gives 100.2 kB.

### What statistical hiding costs

**Coset leaves.** A leaf hash reads a 32-byte tag, which is a hash of the circuit digest, $x$ and $\mathsf{nonce}$, and then $s$ and $u+Ts$. It takes 96 bytes in its first call and 64 in each later one. That comes to 8 calls, against 7 for an untagged leaf with a plain 32-byte salt, and Section 7 adds up the verifier's extra work. The prover must also compute $Ts$ for every leaf. In a proof without children, at $n_r=52$ and $t=48$, its commitment takes 109 ms, against 71 ms with plain salts.

**Hashing the leaf first.** Corollary C.2 shrinks that product. In the same proof, hash the first 52 words of a leaf, and seal their digest with the last three words, so that $a^{\flat}=7$. [We compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that $Ts$ then takes 63 multiplications per leaf in place of 495, and that a leaf still takes 8 calls. The key and shift take 22 words in place of 63, which saves 328 bytes and 5 calls. The verifier spends 1,296 products in place of 927, since it must now compute all seven words of $Ts$ for each opened leaf, three words to a product. Proposition 4 does not cover this variant (Appendix C).

**True randomness.** An attempt needs $8eN$ bytes of salt and a little more, which is 17.0 MB for the two-slot shape and 8.6 MB for the one-slot shape. The hardware source runs at 7.9 MB per second, and delivers these in 2.1 s and 1.1 s. The draws do not depend on the input, so they can be collected ahead, as long as they are used only once. The two-slot step then takes 382 to 402 ms, and the prover uses 190 MB. The tree generator (Theorem 6) removes most of the wait and costs one bit of the bound, but only the padded-challenge variant implements it.

The other shapes in the table of circuits have more leaves. With two slots, the shape tuned for size has $N=46\cdot 2^{13}$ and the one at 148 bits has $N=54\cdot 2^{13}$. With one slot, the shape tuned for size has $N=47\cdot 2^{12}$. [We compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that their salts take 27.1, 31.9 and 13.9 MB, and that each bound is within half a bit of that of the main shape with as many slots.

### A larger profile

Profile P2 has 256 bits per round and 384-bit digests, to serve about $2^{128}$ quantum queries where P1 serves $2^{64}$. With BLAKE2b and 704-bit salts, [our search](../../code/zero-knowledge/statistical-unlinkability/shapes/search_p2.py) finds a hiding shape with $2^{13}$ blocks and $N=121\cdot 2^{13}$, whose proof takes 362 kB and whose verifier makes 3,885 hash calls. [We compute](../../code/zero-knowledge/unlinkable-reproofs/figures.py) that two such verifiers leave 357 of the circuit's 8,127 calls for the rest, and that an attempt would take 90 MB of true randomness, of which 87 MB is salts. For comparison, the two-slot circuit at P1 spends 153 calls beyond two verifiers as the search counts them, and its object is 1 kB longer than the proof that the search counts. The search counts hash calls and not multiplications, and its cost model prices the commitments at about ten times those of the two-slot shape.

Our hardware source would take 11 s to deliver the 90 MB. A 256-bit seed would not do in its place: at $Q=2^{40}$, the $2^{108}$ quantum steps of Appendix C fall short of P2's aim.

Theorem F.2 allows at most 64 openings, and this shape has 121. It is one of the wider formats in Section 3.5 of [the hiding binary-field IOP](hiding-binary-iop.md), with a zone of 512 positions, so Section 4.4 there gives (PWI) and (U). Given (C), the bound on the advantage would be $2^{-148.5}\sqrt{Q}$.

## Appendix H. How the code differs from the specification

The padded-message variant implements Appendices D, E and F, with $R=4$, $\Lambda=768$ and several circuits. It departs from them, or adds to them, in these ways.

- Statements carry no clock, and $\omega$ is a constant made of digits of pi.
- True randomness from the hardware source is an option. By default the code hashes a 256-bit seed with the witness, and expands the result with BLAKE3. This needs BLAKE3 to be a pseudorandom function, which is more than Proposition C.3 assumes. All the draws of one call, the pads among them, are a function of its seed and its input. Replacing these $Q$ derivations one at a time, for each $b$, adds $`2Q\,\mathrm{Adv}_{\mathrm{prf}}`$ to the bound of Theorem D.2. Here $`\mathrm{Adv}_{\mathrm{prf}}`$ is the advantage against that function, keyed by the seed and queried once, of a distinguisher that runs the adversary and $Q$ provers. Appendix C's limits for 256-bit seeds apply, and a longer seed alone would not lift them, since $T$, the masks and the salts are all expanded from one 256-bit hash value.
- An unused slot runs the verifier on a fixed dummy child. The verifier's inversions are enforced even there, so setup tests that the dummy satisfies the circuit.
- Recursive steps that hide take salts of nine words. A proof without children may also take shorter ones, with a weaker bound. Plain 32-byte salts serve the comparison in Appendix G, and are outside Theorem C.1.
- The prover aborts on a few more challenges than $\mathrm{Good}$ excludes. These aborts read only challenges, so they are part of $\mathrm{Out}$.

The code is not constant time, and tests rather than proofs tie it to the specification and to (C). The most direct test follows the proofs of Lemma D.1(d) and Theorem F.2. It takes an object made from one input, replays its challenges, and solves for draws under which a second input gives the same object, apart from the digests of the sealed tree. For this it cuts $d'$ to 14 bits, so that a matching salt can be found.
