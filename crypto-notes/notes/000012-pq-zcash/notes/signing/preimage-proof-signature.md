# A quantum unforgeability bound for the preimage-proof signature

A signing device can approve a payment with nothing but a hash function. Its public key is keyed BLAKE3 on a fixed block, and its signature is a zero-knowledge proof that it knows the hash key. [The page that builds this *preimage-proof signature*](one-call-device-signatures.md) treats classical attackers. Verifying takes 258 hash calls, against 640 for [our hypertree signature](ladder-hypertree-signatures.md), which matters because [a circuit does the verifying](../../04-signing.md). Here we ask whether the signature also resists an attacker who queries the hash in superposition.

The difficulty is the honest signers. A device that stores only its seed cannot count its signatures, so we allow $2^{64}$ for each of $2^{30}$ keys. Each takes about $2^{13}$ hash calls, which makes $2^{107}$ in all. The simple way to treat signers is to count their calls among the attacker's queries. But about $2^{85}$ quantum queries find a collision in any 256-bit hash, by the generic algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002). So a bound that counts $2^{107}$ is vacuous before the attacker has begun.

The way out is that honest signers are not searching for collisions, and nobody can predict what they will hash. So we can move their calls to a private oracle, whose answers are drawn before the game starts. The attacker is then left with the real oracle and a fixed list of honest digests to aim at. Each hash call in a signature has its own tweak, so one query can aim at only one digest per signature. Allowing for $2^{10}$ kinds of firmware, that is $2^{104}$ targets, or a fraction $2^{-152}$ of all digests. It is far easier to draw a lucky challenge in the proof itself, which has probability $\varepsilon\approx2^{-130}$. So the leading term is the one that we would have with no signers at all: $2DT\varepsilon$, for $T$ quantum queries in $D$ sequential rounds.

That is Theorem A. It models the proof's hash as a random oracle, lets the attacker corrupt keys adaptively, asks for firmware that meets the rules of Section 1, which keep two different proofs from sharing their masks, and assumes that keyed BLAKE3 is one-way in its key. If it is as hard to invert as a random function, we get the figures below. On this page *bits* means $\log_2$ of the $T$ at which a bound reaches 1, rounded down.

| Bound, in bits | Classical | Quantum, any depth | $D=2^{62}$ | $D=2^{40}$ |
|-|-:|-:|-:|-:|
| Preimage-proof signature, the usual XOR queries | 128.2 | 64.4 | 66.9 | 88.9 |
| The same, if one query does a whole Grover step (Lemma Ph) | 128.2 | 63.9 | 65.9 | 87.9 |
| [The 640-call hypertree](device-authority-quantum.md), either kind of query | 127.9 | 62.9 | 63.9 | 85.9 |

The theorem is for a slightly rearranged signer, whose signatures take no more hash calls to verify. It holds for any number of opened columns from 18 to 30, and the table is for the default of 23. Proposition B reaches the same bits for the original prover, in a narrower setting. In both, one-wayness is an assumption of its own. With so many keys and signatures, the level that we need does not follow from BLAKE3's 128-bit claim, even through our reductions to its pseudorandomness (Lemma O).

Once a circuit verifies the signature, its hash can no longer be an oracle. Section 4 works out what that costs in [the registry design](../systems/registry-specification.md), our hash-based ledger with a fixed table of circuits. Spend authority, that only approved spends pass, takes one more use of the random-oracle heuristic. As for the hypertree, it also needs each session with a device to act as one atomic call, which the design's device rules give for a host that does not see how long the device computes (Lemma AR). It also needs the additions to the design in Section 7 of [the device bound](device-authority-quantum.md), and two rules that keep the roles and schemes of keys apart (Section 1). Supply integrity, that no value is created, takes no more than before. None of this covers faults, which can reveal our signer's key (Section 6).

## 1. The signature and its games

### The proof in brief

Write $`h_{\mathsf t}(k;M)`$ for one BLAKE3 compression with key $k$, block $M$ and a 64-bit *tweak* $\mathsf t$ in the counter field. Digests have $n$ bits, and $p=2^{-n}$. A secret key $sk=(ask,cn)$ is a spend key of $\kappa$ bits and a *mask secret* of $\kappa'$ bits. The public key is $ak=f(ask)$, where $`f(k)=h_{t_f}(k;M_0)`$ for a constant tweak and block. Until Section 5, $n=\kappa=\kappa'=256$.

The protocol is steps 0 to 9 in Section B of [the signature's page](one-call-device-signatures.md). We keep most of its notation, but write $cn$ for its $cs$, $bh$ for $\beta$, $N_l$ for $N$, $\mathsf e_0,\mathsf e_2$ for the messages $\epsilon_0,\epsilon_2$ of step 8, and $`\Omega^*`$ also for the weights $A$ that are sent. The prover lays out the *trace* of $f(ask)$, its intermediate values, in rows 0 to 15 of a matrix over $`K=\mathbb F_{2^{64}}`$. It fills the rest of these rows with *masks*, the randomness that hides the trace, and adds mask rows $G$ and $D_e$. Each row is a polynomial with $k'=t+19$ coefficients, which it evaluates at $N_l=64t$ points. The values at one point form a *column*, and each column is a Merkle leaf. The leaves fall into $t$ trees, whose roots are the *cap*. By default $t=23$, so that $k'=42$ and $N_l=1{,}472$.

The prover then sends $R$, which tests the rows' degree by random combinations over $K$ and the larger field $`F=\mathbb F_{2^{192}}`$. It runs 32 rounds, mostly of sumcheck, over $`E=\mathbb F_{2^{128}}`$. Their messages are hidden by one-time *pads*, committed in the last ten coefficients of the rows, the *zone*. It ends with a masked combination $Y$ of the rows and some public weights $`\Omega^*`$, and the last challenge opens one column in each tree. Before every challenge but the first it *grinds*: it tries nonces until the hash state has $g$ zero bits.

Each hash call of a proof has its own tweak, which we call its *position*, and $`N_{\mathrm{pos}}`$ counts them. The *tree positions* are three chained *leaf calls* (0 to 2) for each column, the nodes, and a chain of $\lceil t/2\rceil$ calls that absorbs the cap. The *transcript positions* are the call $s$ that absorbs the statement $ak\Vert m$, and the calls above it that absorb the messages, [82 of them](../../code/signing/preimage-proof-signature/sets.out) at $t=23$. A *slot* is a field of an input that holds the digest of another position, its child. No position has two parent slots, and the positions fall into $h$ *classes*, with children in lower classes than their parents. Two further tweaks serve the *squeezes*, which stretch a state into a longer challenge and take no other input.

Our verifier $V^\circ$ is the one that a circuit runs, with $k_V$ hash calls. It takes the cap, all siblings and the opened entries of the mask rows as free inputs, and it does not test rule A3 below.

### Parameter sets

A *parameter set* fixes $t$, with $18\le t\le30$, and the grinding bits $g\le12$ for each of five kinds of round. These are the round of $\tau$ in step 1, the rounds with two roots (steps 2, 3, 5, 7 and 8), the round of $\theta$ in step 4, the *switch* rounds of step 6, and the last round. The upper limit on $t$ leaves room for the $6t$ bits of the indices in the last state and its squeeze. Sections 2 and 3 hold for every parameter set. [We compute](../../code/signing/preimage-proof-signature/sets.py) the following, where $\varepsilon_0$ is the round error of Lemma RBR.

| Set | $t$ | $g$, in the order above | $\varepsilon_0$ | $`N_{\mathrm{pos}}`$ | $h$ | $k_V$ |
|-|-:|-|-|-:|-:|-:|
| Default | 23 | 9, 3, 5, 3, 10 | $2^{-130}(1+2^{-70})$ | 5,339 | 102 | 258 |
| | 24 | the same | $2^{-130}$ | 5,568 | 103 | 266 |
| | 26 | the same | $2^{-130}$ | 6,028 | 107 | 284 |
| Tighter | 24 | 10, 5, 7, 4, 8 | $2^{-132}$ | 5,568 | 103 | 266 |

The first three are the sets of the signature's page. With their grinding, $\varepsilon_0$ stays near $2^{-130}$ for $23\le t\le27$. Below that the last round sets it, and above it the degree test. Outside that range no grinding of at most 12 bits brings $\varepsilon_0$ down to $2^{-128}$. The best values are $2^{-102}$, $2^{-126}$, $2^{-123.8}$ and $2^{-108.5}$ at $t=18$, 22, 28 and 30. Figures are for the default set unless we name another.

### Rules for the signer

We write AP for the signature, and $`\mathrm{AP}^*`$ for its form under rules A1 to A6. None of them adds a hash call to the circuit.

- **A1 (order).** The cap is absorbed first and the statement after it, and the first challenge $\gamma$ comes from $s$. So even the input that holds $m$ is unpredictable.
- **A2 (interleaving).** $`\Omega^*`$ is interleaved with $Y$, and long messages are cut into blocks, so that each call above $s$, the last of a message included, holds two 64-bit words of $R$, of a padded message, of $\mathsf e_2$ or of $Y$.
- **A3 (good challenges).** The prover skips nonces whose challenge is not *good*. For the challenges $u_0,\dots,u_3$ of step 7, this means that $u_0\notin K$, that $u_2u_3\ne0$, and that after each round the folded vector of weights on zone coefficient 8 is nonzero. For the challenge $\lambda$ of step 8, it means that $\lambda\ne0$ and $\mathrm{Dl}(\lambda)\ne0$, with $\mathrm{Dl}$ as in Lemma Z.
- **A4 (tweaks).** The registry design sorts tweaks into numbered *families*, and leaves 11 and 12 unused. The tweaks for positions, squeezes and rule A5 lie in family 11, with its four level bits zero, and name the parameter set. The tweak $t_f$ lies in family 12.
- **A5 (masks).** Let $bh$ name the firmware build and its parameters. The *mask key* is the full digest $`kc=h_{\mathsf t}(cn;ak\Vert bh)`$. All masks come from the 32-byte *mask cells* $`h_{\mathsf t_j}(kc;m\Vert rnd)`$, where $rnd$ has 256 bits and need not be secret.
- **A6 (keys and inputs).** The key $sk=\mathrm{H2}(\text{seed};\text{network},\text{branch},\text{index},\text{type},\text{alg})$ is used nowhere else. Here H2 is the design's key-derivation hash, and alg names the signature scheme. The device takes $ak$ from its own trace. From the moment $rnd$ is fixed until its output ends, it reads nothing new from the *host*, the untrusted computer that drives it. (This is clause RR2 of [the review rule](device-authority-quantum.md); input that is read again falls under Assumption AR of Section 4.) Its runs meet the condition FR below.

Two more rules play no part in Theorem A. Rule A7, on other parties' keys, comes at the end of this section, and A8 is against faults.

- **A8 (faults).** The device runs twice and compares, as Section 6 describes. The tags, second pass, trace check and firmware hash have tweaks of their own, are keyed by at most one more mask cell, and change no message. So our games omit them.

### Builds and fresh masks

One key may be used with many *builds* of the firmware, and we let the attacker choose them. A build *conforms* if it meets A1 to A5 and these conditions.

1. It maps the bits of the mask cells bijectively to masks and unused bits.
2. It skips nonces by tests that include A3. The tests read only transcript states, squeezes and, from step 4 on, that step's messages $(\bar a,\bar b)$. For every history and every choice of squeeze functions, they pass at least half of the states that have the $g\le12$ zero bits.
3. Its order for trying the $2^{64}$ nonces depends only on those values, on $ak$, $m$, $rnd$ and $bh$, and on the messages sent.
4. It outputs steps 0 to 9 and nothing else.
5. Its bijection, the inverse, its tests and its order come as classical programs, each of which reads only the inputs named here and has a fixed running time. Our reduction runs these programs, so their cost must fit in the time $w$ that Section 3 allows for simulating a run.

Without the last condition, a build could try every key, at no cost to the attacker, and spell out the right one in its nonces.

A build may give up after a public number of tries. We treat that as an interruption: the game finishes the run and cuts the output, and a restart is a new run.

The *kind* of a build is its list of tests with its parameter set. The $B'$ kinds are listed before the game starts. The rest of a build may be named at first use, with at most $B$ values of (parameter set, $bh$) per key. Different parameter sets have disjoint positions, and $\varepsilon$, $`N_{\mathrm{pos}}`$ and $h$ are then maxima, over the sets of the kinds and every set that $V^\circ$ accepts. A key does not name its set, so a forger can pick the weakest that $V^\circ$ accepts.

A *run* is a tuple $(u,b,m,rnd)$ of key, build, message and randomness. There are $U$ keys with at most $q$ runs each, at most $q_m\le q$ runs for one key and message, and $N_r$ in all. Our reduction draws each run's randomness before it knows the message, so it uses the *name* $(u,\text{kind},i)$ for the $i$-th run of key $u$ on builds of that kind. There are $N=UB'q\ge N_r$ names.

Two different proofs from one set of masks open enough columns to interpolate the trace, almost always, and so reveal our signer's key. Section F of [the signature's page](one-call-device-signatures.md) demonstrates this with two builds that share an identifier. So we need **freshness (FR)**: different runs differ in $(u,\text{parameter set},bh,m,rnd)$. Each key must get it in one of two ways, and $\mathrm{fr}$ bounds the probability of failure.

- **H0 (the build rule).** Builds with the same parameter set and $bh$ compute the same function. The attacker may then choose $rnd$, which covers a stuck or replayed generator, and $\mathrm{fr}=0$.
- **H1 (device randomness).** The device draws $rnd$ with min-entropy $e_r$ given the past, reading neither keys nor oracle, and the attacker learns it. Builds may share $bh$, and $\mathrm{fr}=N_rq_m2^{-(e_r+1)}$. Our reduction runs the generator too, so it must be a classical program with coins, whose cost fits in $w$ as in condition 5.

A deterministic signer is the case H0 with $rnd=ak$. For it $q_m=B$, and $Bp$ replaces $UBp$ in the term $e_c$ of Theorem A.

### The attacker and the games

In **model M′**, family 11 is a random oracle with $n$-bit outputs. For the real hash, this is [our assumption on keyed BLAKE3](../systems/hash-modes.md) with tweaks in the counter. Family 12 is the concrete compression function, as it must be, since the proof is about the code of $f$. The other families are arbitrary, or are oracles as in model M of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md), which idealizes the whole compression function. Labels K1 to K7 and S1 to S7 refer to that page.

The attacker $\mathcal A$ is a machine of class X, from Section 2 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md): a classical program that drives a quantum circuit, here with memory that it can read in superposition. Its budget is $(T,D,T_c)$. It has $T$ units of time in $D$ sequential rounds, where a unit is one query or $g_u$ gates, and $D$ always means $\min(D,T)$. Between rounds it has $T_c$ classical units, at any depth. The challenger $\mathcal C$ makes its classical queries for it and never repeats one. We count the calls of $V^\circ$ in $T_c$ too, so $T_c\ge k_V$, and put $T_b=T+T_c$. Quantum queries XOR the answer into a register, except in Lemma Ph.

**Game SIG$`(U,q,B;T,D,T_c)`$.** The challenger draws $U$ uniform secret keys and sends the public keys. The attacker makes classical requests of three kinds.

- $\mathrm{Sign}(u,b,m,rnd)$ performs a run, while the attacker waits. A repeated request gets the same answer, and an interrupted one gets a prefix of it. A key that passes $q$ runs counts as corrupted, and its further runs count in $T_c$. This limit belongs to the game, and the device keeps no count.
- $\mathrm{Corrupt}(u)$ returns $sk_u$, and that key signs nothing more.
- $\mathrm{Ver}(ak,m,\pi)$ accepts the exact bytes of an honest signature without hashing, and otherwise runs $V^\circ$.

The event *Forge* is that $V^\circ$ accepts $(ak_u,m)$ for an uncorrupted key $u$ that has not signed $m$, where an interrupted run counts as signing even if it sent nothing. The game then stops, and $`\mathrm{Adv}_{\mathrm{SIG}}=\Pr[\text{Forge}]`$. Since $q$ counts runs, signing $2^{64}$ messages once on each of $2^{10}$ builds takes $q=2^{74}$.

**Game OW$`(U)`$.** An *inverter* gets $f(k_u)$ for $U$ uniform keys, and may *open* any of them to learn $k_u$. It wins with a preimage of an unopened $f(k_u)$, or if two of the images are equal.

The *generic value* of OW is its bound when $k\mapsto(f(k),\text{trace})$ is a random oracle that gets the inverter's whole budget (Lemma O(ii)). That the real $f$ meets it is an assumption. We make it for programs that someone can exhibit, with no advice about $f$, as in Section 6 of [the tower theorem](../recursion/tower-theorem.md). By Markov's inequality, a given oracle machine exceeds $2^j$ times the generic value for at most a fraction $2^{-j}$ of all functions, and $j=20$ changes none of the bits in the opening table. The games of Proposition D are read in the same way.

Unless we say otherwise, figures take $U=2^{30}$, $q=q_m=2^{64}$, $B=B'=2^{10}$, $e_r=256$, $T_c=2^{52}$ and $g_u=2^{13}$. So $N_r=2^{94}$ and $N=2^{104}$. The *constant term* of a bound is its value at $T=0$. At these counts $\mathrm{fr}=2^{157-e_r}$ under H1, which says nothing up to $e_r=157$, and at $e_r=234$ equals the rest of Theorem A's constant term, about $2^{-77}$.

In the figures $T_c$ counts only classical queries, which is all that Theorem A and Proposition B read of it outside the term OW. Requesting and reading $2^{94}$ signatures takes no query, but about $2^{98}$ units. We charge that work to the inverter alone, and beside its $2^{111}$ units it changes no figure.

### What the registry design adds

Only Section 4 and its figures need these two steps.

*The modular form.* The design's own game has seeds, keys made on demand, and *sealed blobs*, which a device encrypts and authenticates for the host to store. Section 3 of [the device bound](device-authority-quantum.md) reduces it to SIG. Let the devices obey its rules XK, R1 and R6, encode the inputs of H2 injectively (R8), make no faults, and act as atomic calls. By A4 and A6, $sk$ then enters only key generation and signing, whose calls lie in families 11 and 12 and so avoid H2, the seed's other uses and the ledger's hashes. The public key $ak$ is not a digest of a longer one. So the reduction applies, and gives

```math
\sqrt{\mathrm{Adv}_{\mathrm{DEV}}}\le2\sqrt{DT}\left(\sqrt{e_1}+\sqrt{e_2'}\right)+\sqrt{\mathrm{Adv}_{\mathrm{SIG}}+l(e_1+e_2')+V_b2^{-\tau}+4U'^22^{-\kappa}}.
```

Here $e_1=U_s2^{-\kappa}$ for $U_s$ seeds, and $e_2'=U'2^{-\kappa}$ for $U'$ derived keys per purpose. The challenger makes $l$ hash calls outside the signature, and the attacker has $V_b$ tries at a blob's $\tau$-bit tag. The forger in SIG runs the attacker and the challenger once. It makes the attacker's $T$ queries in $D$ rounds, each with a lookup among at most $5U'$ entries, and its $T_c$ takes in the challenger's calls.

*The typeless step.* A note's *policy* is a hash tree whose leaves say who may spend it, and under which alg. By the design's rule A, a leaf holds either *direct* keys, which sign the payment, or a *chain* key, which certifies a delegate's key $sub$ to sign it. A payee also has *identity keys*, which sign its list of addresses, and a payer saves the payee as a *contact* under a digest, cid. A hypertree key shows its type and parameter set, but our $ak$ shows neither a type nor an alg. So we add two rules. The first is that a device certifies only under a chain key. The second is this.

- **A7 (foreign keys; for Corollary C).** Another party's key is always handled as a pair (alg, key). A delegate's key is shown and compared as (alg, $sub$), and a device certifies it only under the alg of its own leaf. The digest cid absorbs the alg of each identity key, and the payer verifies under that alg.

Theorem 2(a) of [the device bound](device-authority-quantum.md) says that, barring forgeries and collisions, every spend under an honest policy was approved on the right devices. With the added rules it holds although $V^\circ$ sees no types, because the devices keep them apart. A key already signs only a digest computed in the same request (rule R4 there), and a chain key does nothing but certify (the design's rule D5). A direct key read as a chain key would have to sign a certificate, which our first rule forbids. A chain or identity key read as direct or as $sub$ would have to sign a payment, which it never does. So rule A's test of the type of $sub$ can go.

That theorem calls a key *sound* if its device is uncorrupted, it is within its $q$ runs, and it has the leaf's alg. Enrollment must ensure the last for both keys of a leaf, and A7 ensures it for $sub$. Without A7, a host could present one of our keys as a hypertree key wherever that scheme is registered. One of $2^{30}$ keys has the right parameter bits with probability $2^{-10}$, and the hypertree's 128-bit node labels would then set the level. With A7, the clause on contacts in Theorem 2(d′) also holds as written. It does so only in the game where each accepted proof's witness is handed over, since the events that Section 4 carries through the recursion say nothing of contacts.

## 2. Lemmas

### The protocol

A prover who has no preimage needs a lucky challenge. To make that precise, let a *prefix* $rd$ consist of $ak$, the $N_l$ columns, and the messages and challenges so far. The extractor $\mathcal E$ interpolates the rows on the points that agree with $R$, and reads the key from the trace's initial state.

**Lemma RBR (round-by-round knowledge).** Every prefix that ends in a prover message has a set of *bad* values for the next (state, squeeze), of density at most $\varepsilon_0$, the largest product of a fraction in the table below with $2^{-g}$. If a transcript is accepted and none of its values is bad, $\mathcal E$ returns a $k$ with $f(k)=ak$.

*Proof.* This is Lemma 4 of [the signature's page](one-call-device-signatures.md) with no column erased, followed by its Lemma 1. That proof reads only the order of messages and challenges, which A1 and A2 keep. It follows the error between the verifier's claim and its true value on the interpolated rows. It takes the pads as arbitrary committed values, so pads that break the honest relations only shift the error by an offset that is fixed in advance. In each round a few challenges, the *roots*, can cancel the error. A value is bad if it gives a root and has its $g$ zero bits. The count of roots reads neither $g$ nor, outside the first and last rounds, $t$. In the last round the columns agree with a false row at no more than $k'-1=t+18$ points, and for $t\ge18$ the best spread puts two in 18 trees and one in each of the others.

| Challenge | Fraction that are roots | Default $g$ |
|-|-|-:|
| $\gamma$, for the degree test | $\binom{N_l}{k'+1}(6/\vert F\vert)^2\cdot18/\vert K\vert$, or $2^{-162.4}$ at $t=23$ | 0 |
| $\tau$, in step 1 | $63/2^{128}$ | 9 |
| Each round of step 2, each *plain* round (steps 3, 5 and 7), and $\lambda$ | $2/2^{128}$ | 3 |
| $\theta$, in step 4 | $6/2^{128}$ | 5 |
| Each switch round (step 6) | $1/2^{128}$ | 3 |
| The last, which picks the columns | $`\max(2^{18-6t}+3/\vert F\vert,\ 7/2^{128})`$ | 10 |

The largest of these densities is $\varepsilon_0$. $\square$

The state at $s$ feeds two calls, a squeeze and the next transcript call, while the extraction lemmas below want every digest to have one parent. We remove the squeezes by fixing them in advance.

**Lemma Q (squeezes).** Suppose that $2^n\varepsilon_0\ge2^{120}$, raising $\varepsilon_0$ if it is smaller. Draw the squeeze functions $\mathrm{sq}$ first, and publish them. Except with probability $`d_Q<\exp(-2^{38})`$, every bad set then has density at most $\varepsilon=(1+2^{-40})\varepsilon_0$ in the state alone.

*Proof.* For a fixed prefix, the events that $(y,\mathrm{sq}(y))$ is bad are independent over the states $y$, and their expected number is at most $2^n\varepsilon_0$. Chernoff's bound gives $\exp(-2^{-80}\cdot2^{120}/3)$, and there are fewer than $2^{2^{24}}$ prefixes. $\square$

Next, a signature shows nothing of the trace, even though the prover picks its own nonces. With $\delta$ as in the signature's definition of good challenges, and $\langle8\rangle$ for zone coefficient 8, put $`\mathrm{Dl}(\lambda)=\Omega^*\langle8\rangle+\lambda\delta/(u_2u_3)`$.

**Lemma Z (the view).** Fix a valid trace and a table of hash answers, indexed by position and try. Take uniform masks and the first nonces that pass a conforming build's tests. Then the following are jointly uniform: all messages other than $\mathsf e_0$ and $`\Omega^*`$, and rows 0 to 15 at the $t$ opened points and at any one more point. The challenges determine $`\Omega^*`$, and the verifier's final identity determines $\mathsf e_0$. The entries of $G$ and the $D_e$ at those points follow from $Y$, $R$ and the rows. Each test of A3 excludes at most $2^{64}+2$ values of $E$.

*Proof.* The messages $(\bar a,\bar b)$ are pads 52 and 53 plus terms in the witness. Earlier tests read only states and squeezes, and later ones read only $(\bar a,\bar b)$ besides. So these two are uniform, and fixing them fixes every challenge. Each of the other 46 messages of steps 2 to 6 is its own pad plus terms in the witness. They too are uniform, and they fix the zones of rows 0 to 10. Fix the zone of row 11 as well.

The zones of rows 12 to 15 have weight zero. Folding them by $u_0$ and $u_1$ gives a uniform vector in $E^{10}$, because the $K$-span of the folding weights holds 1 and $u_0\notin K$. An affine map takes this vector and $G$ to the messages of step 7, $\mathsf e_2$ and $Y$. The proof of Lemma 5 on [the signature's page](one-call-device-signatures.md) uses $u_2u_3\lambda\ne0$ to reduce the map to three equations in three entries of $G$, with determinant $`(u_2u_3)^2\,\mathrm{Dl}(\lambda)`$. So the map is onto.

The $t+1$ lowest coefficients of a row are masks. They span the polynomials of degree at most $t$, and so map bijectively to the values at $t+1$ points. On those coefficients $G$ masks $Y$, and the $D_e$ mask all of $R$. Completeness gives $\mathsf e_0$.

Last, the weights on zone coefficient 8 start nonzero, since pad 44 has weight 1, and a nonzero vector folds to zero for at most one challenge. So $`\Omega^*\langle8\rangle\ne0`$ after good challenges, and $\mathrm{Dl}$ has at most one root. $\square$

### Collisions between honest signatures

With $2^{104}$ names, the birthday bound on two honest digests agreeing at some position is $2^{-36.6}$. Simply adding that would swamp the rest of the constant term. But such a collision is of little use to a forger. It only leaves the extractor unsure which of two honest subtrees to read, and allowing for both doubles the extraction error in that rare case. So honest collisions can multiply the error, by a factor very near 1.

**Lemma C (selections).** Give each of $N$ names an independent uniform digest at each position. A *selection* picks, for each position and each value taken there, one name with that value. The expected number of selections is at most $e^\mu$, where $`\mu=N_{\mathrm{pos}}N^2p/2`$.

*Proof.* A value that $i$ names take contributes a factor $\max(1,i)\le1+\binom i2$. Expanding the product counts sets of $j$ disjoint colliding pairs. Disjoint pairs collide independently, each with probability $p$, so the expectation is at most $\sum_j\mu^j/j!$. $\square$

### Extracting from quantum queries

[Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle lets a reduction keep a database $\mathrm{Db}$ of the attacker's queries in superposition, and measure it at the end. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) use it to extract from hash-based proofs. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract without rewinding from commit-and-open protocols, also over Merkle trees, and so improve the quantum bound for the signature Picnic. [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/756) give a tight proof against quantum queries for a three-round form of SDitH. We work in the game KS of [our one-layer analysis](../quantum-proofs/one-layer-fold-quantum.md), where $\mathcal A$ has budget $(T,D)$ and $\mathcal C$ makes $T_c$ classical queries, one at a time and without repeats. A *cell* is the oracle's entry for one input, and here it holds just a digest.

The *walk* from an entry $z$ follows each slot down to the entry that has the named digest, and so reads off a prefix $rd(z)$. A column that it cannot resolve reads as zero. Let $g_z$ be the event that the walk is unambiguous (no slot has two matches), that it resolves every transcript position below $z$, and that the value of $z$ is bad for $rd(z)$. Let $\mathrm{CL}$ be the event that two entries at one position share a digest. If neither occurs, every accepted proof whose calls are in $\mathrm{Db}$ yields a key (Fact 0 there).

The proofs below *unroll* an event, as that page does, and use its notation. The event's amplitude is a sum of errors, one for each step that could make it true. Orthogonal errors form a *group*, within which squares add, and norms add across groups. By Lemma A(1) there, a query $\hat{\mathsf U}$ moves a cell into or out of a set $L$ of density $d$ with squared amplitude at most $3d$.

**Lemma P (pairs).** (i) $`\Pr[\mathrm{CL}]\le6T_bp\,(\sqrt{DT}+\sqrt{T_c})^2`$.

(ii) Let $\mathcal C$ also *mark* cells, and make $N_r$ more queries to marked cells. Let $`c_{xx'}`$ project on the event that $x$ and $x'$ are in $\mathrm{Db}$ with equal digests and are not both marked, and put $X=T_b+N_r$. With the state $\psi$ for each pair read at any moment of its own,

```math
\sum_{\{x,x'\}}\Vert c_{xx'}\psi\Vert^2\le\mu_0=6p\left(\sqrt{DTX}+\sqrt{T_cX+N_rT_b}\right)^2.
```

*Proof.* Unroll each pair, and apply Minkowski's inequality in $\ell_2$ over the pairs. Marking only shrinks $`c_{xx'}`$. In a round of $k$ inputs, a pair's squared error is at most $3p$ if one cell is queried and the other is in $\mathrm{Db}$, and $12p$ if both are queried. These sum to at most $6pkX$, and the rounds make $D$ groups (or $T$, by S5). The challenger's queries make two groups per pair, one for $x$ and one for $x'$, since it queries each at most once on a branch. Use $(a+b)^2\le2a^2+2b^2$. A query costs $3p$ per partner, and a cell has at most $X$ partners, or $T_b$ if it is marked. $\square$

Part (ii) is for Proposition B. The next lemma is the extraction error, whose leading term is $2DT\varepsilon$. Its new part is the second form of $r$. The first form squares to at least $3T_c^3p$, as if classical queries could find collisions at the quantum rate, and is vacuous once $T_c$ nears $2^{85}$. The second leaves room to run the verifier $2^{94}$ times, or $T_c=2^{102}$.

**Lemma F (extraction beside classical queries).** Put $e_2=2\varepsilon+4\varepsilon^2$ and $\bar p=3p(1+\sqrt{6T_bp})^2$, and

```math
r=\min\left(T_c\sqrt{3pT_b},\ \ \sqrt{3N_{\mathrm{pos}}T_cT_bp}+T_b\sqrt{45N_{\mathrm{pos}}T_cp\,(\varepsilon+T_bp)}\right),
```

```math
a=\sqrt{e_2T_c}+\min\begin{cases}T\sqrt{e_2}+\sqrt{4p/3}\;T_b^{3/2}\\ T\sqrt{e_2}+T\sqrt{3pT_b}+r\\ \sqrt{e_2DT}+\sqrt{\bar p\,(N_{\mathrm{pos}}+2h)\,DT_b\min(T_b/2,T)}+r.\end{cases}
```

Let $t_1$ be the bound of Theorem 1 of [the one-layer analysis](../quantum-proofs/one-layer-fold-quantum.md) for $T_b$ queries. Let $\mathrm{cl}$ be the smaller of Lemma P(i) and that page's collision bound $\mathrm{col}(T_b)\approx\frac89T_b^3p$. Then

```math
\Pr[\mathrm{CL}\text{ or some }g_z]\le\mathrm{ks}=\min(t_1,\ \mathrm{cl}+a^2).
```

For a classical attacker the bound is $T_b\varepsilon+T_b^2p/2$.

*Proof.* All but the second form of $r$ is Theorems 1, 2, 3 (with no light position) and 3′ of that page, with the challenger's steps taken one at a time. A query of $\mathcal C$ at an input $x\ne z$ is then a step of its own. The walk above the position of $x$ is fixed, so $g_z$ is constant in the cell $x$ off a set of density $p$. As in the proof of Theorem 2 there, the squared error is at most $3p$ for each $z\in\mathrm{Db}$, or $3pT_b$ in all. The $T_c$ steps add in norm, which gives the first form of $r$.

For the second form, choose the contractions in the unrolling so that they keep the walk from $z$. For a step at $z$ itself take $L\mathsf UL$. For a step on a class take $GMG$, with $M$ the part that keeps every pattern; the error is then $G(V-M)Q\psi+G\hat{\mathsf U}(1-Q)\psi$, whose norms Theorem 3 bounds. For a single input $x\ne z$ at position $b$, let $L$ say that $x$ has the digest that the walk names at $b$. Take the diagonal blocks, and the rest has norm at most $\sqrt{3p}$.

A query of $\mathcal C$ at $x$ now makes two errors. Either $x$ joins the walk, which gives $g_zL\hat{\mathsf U}(1-L)\psi$, or it leaves, which gives $g_z(1-L)\hat{\mathsf U}L\psi$. Group the first kind by position. On one branch, two such errors hold different inputs at $b$ from then on, so they are orthogonal. If $\mathcal C$ makes $n_b$ queries at $b$, the total is $\sum_b\sqrt{3pT_bn_b}$ with $\sum_bn_b\le T_c$, which is at most the first term.

To leave the walk, $x$ must already be on it, which is itself unlikely. Let $`j_{zx}`$ be the event that $x\in\mathrm{Db}$, that $g_z$ holds for $\mathrm{Db}$ without $x$, and that this walk names the digest of $x$ at $b$. The squared error is at most $`3p\Vert j_{zx}\psi\Vert^2`$. So $T_c$ groups give $\sqrt{3pT_c\Lambda}$, where $`\Lambda=\sum\Vert j_{zx}\psi\Vert^2`$, with each term read when $\mathcal C$ queries $x$.

Now unroll $`j_{zx}`$ in single inputs $x'$, in $T_b$ groups (S5). With the other cells fixed, $`j_{zx}`$ is a set of density at most $\varepsilon$ if $x'=z$, and otherwise is constant off a set of density $p$. The digest named at $b$ depends only on higher positions, so it takes at most two values as the cell $x'$ varies. Each has at most two candidates $x$, since the walk is unambiguous. That makes at most $`2N_{\mathrm{pos}}`$ pairs for $z=x'$, and $`4N_{\mathrm{pos}}+1`$ for each other $z$. Hence $`\Lambda\le15N_{\mathrm{pos}}T_b^2(\varepsilon+T_bp)`$, which is allowed to exceed 1.

For a classical attacker, say that a new query *clashes* if its digest equals that of an earlier entry at its position, or the slot for its position in an earlier entry. An earlier entry offers at most one such target, since it lies either at that position or at the parent's, where one slot is for this child. So a clash has probability at most $T_b^2p/2$, and it includes $\mathrm{CL}$. Without a clash, each entry on the walk from $z$ is older than the entry that names it. Then $rd(z)$ is fixed before $z$ is answered, and the answer is bad with probability at most $\varepsilon$. $\square$

A step of Grover's search takes two XOR queries, one to compute the hash and one to erase it. Bounds are often quoted as if it took one, and the next lemma lets us count that way too. A *phase query* $(x,\chi)$ multiplies the state by $\chi(H(x))$, where $\chi$ is any function of modulus 1 on digests, named in the attacker's register. Characters give XOR queries, and a Grover step is a single phase query.

**Lemma Ph (phase queries).** For phase queries and a set of density $d$, Lemma A(1) and (2) of [the one-layer analysis](../quantum-proofs/one-layer-fold-quantum.md) hold with $5d$, $6d$ and $4d+d^2$ in place of $3d$, $4d$ and $2d+4d^2$. So Lemmas P and F hold with $4\varepsilon+\varepsilon^2$ for $e_2$ in the attacker's terms, with $\varepsilon$ and $p$ multiplied by $5/3$ in the terms for links and pairs (those without $e_2$), and with

```math
t_1=\frac{20}{9p^2}\left((\varepsilon+T_bp)^{3/2}-\varepsilon^{3/2}\right)^2,
```

which at $\varepsilon=0$ replaces $\mathrm{col}$. K1 to K3, K3c (Section 3) and K4e are unchanged. The inverter of Theorem A spends two queries on each phase query and computes $\chi$ between them. So there $\chi$ must be a circuit that the attacker's budget pays for, since a free $\chi$ could spell out a key.

*Proof.* For fixed inputs and functions $\chi$, a round is a tensor product of diagonal operators $O$. Let $\phi$ be a cell's uniform state and $\bot$ its empty state. The map $`J=1-(\phi-\bot)\phi^*`$ takes the span of the digests onto the *real* states, those orthogonal to $\phi$. So $`\hat{\mathsf U}=JOJ^*`$ is a contraction that equals the query on real states, and its adjoint has the same form. For $\psi'=u\bot+v$ outside $L$, put $a=\langle\phi,v\rangle$ and $`w=J^*\psi'=(u-a)\phi+v`$, so that $\Vert w\Vert^2=\Vert\psi'\Vert^2-|a|^2\ge|u|^2$. Then

```math
L\hat{\mathsf U}\psi'=(u-a)LO\phi-\langle\phi,Ow\rangle L\phi
```

has norm at most $`\sqrt d\,(2\Vert w\Vert+|a|)\le\sqrt{5d}\,\Vert\psi'\Vert`$. If $\psi'=(1-L)\psi$ for a real $\psi$, then $`|a|\le\sqrt d\,\Vert L\psi\Vert`$, which gives $4d+d^2$. And $L(\hat{\mathsf U}-O)L$ is three terms of norm at most $d$, which removing the diagonal at most doubles.

Lemma C and Theorems 2, 3 and 3′ of that page, like our Lemmas P and F, use only these bounds and the contraction. Its Theorem 1 becomes K4c on the same flip densities. K1 to K3c use only that a query is controlled by one cell. $\square$

The leading term becomes $4DT\varepsilon$. At $D=T$ and small advantage, Grover's search attains it.

### One-wayness

**Lemma O (one-wayness).** Let $\mathrm{PRF}(U)$ be the advantage in telling $`h_{t_f}(k_u;\cdot)`$, for $U$ keys, from random functions. The distinguisher makes two classical queries per key, to $M_0$ and to one other block. Write $\mathrm{PRF}$ for $\mathrm{PRF}(1)$.

(i) $\mathrm{OW}(U)\le U\cdot\mathrm{OW}(1)$. If $f$ keeps $\kappa-j$ bits of an output of at least $\kappa$ bits, $\mathrm{OW}(1)\le\mathrm{PRF}+2^j(\mathrm{PRF}+2^{-\kappa})$.

(i′) If $j=0$ and no key is opened, $`\mathrm{OW}(U)\le5\,\mathrm{PRF}(U)+(U^2/2+2)2^{-\kappa}`$.

(ii) Let $f$ have at least $\kappa$ bits. With $e_o=2U2^{-\kappa}$, the generic value is given by $\sqrt{\mathrm{OW}(U)}\le2\sqrt{DTe_o}+\sqrt{(T_c+1)e_o+2U^22^{-\kappa}}$.

*Proof.* (i) Guess $u$ and make the other keys; if one of them has the same image, output it. For one key, the inverter succeeds on a uniform target with probability at least $\mathrm{OW}(1)-\mathrm{PRF}$. That probability is $2^j$ times the probability that on $f(k)$ it returns $k$ itself, which the whole output on the second block tests.

(i′) We follow Lemma 8 of [the signature's page](one-call-device-signatures.md). Let the targets be $f(k_u)$ on a uniform subset $J$ of the users, and uniform elsewhere. Summing over the keys for a target shows that a preimage off $J$, and the key itself on $J$, are returned with the same probability $a$. Using our own keys on $J$ and the PRF game's oracles off it gives $r/2\le a+\mathrm{PRF}(U)$, where $r$ is the probability of a win by a preimage. Using the oracles on $J$, with the second block as a test, gives $a\le\mathrm{PRF}(U)+2^{-\kappa}$. A test for equal images bounds the other wins by $\mathrm{PRF}(U)+U^22^{-\kappa}/2$. All of these reductions run the inverter once, so they [hold for quantum inverters](../../12-quantum-proofs.md).

(ii) This is pass 3 in Theorem 1 of [the device bound](device-authority-quantum.md), with one node per key. Draw the keys and their cells first, and answer opened keys from that table. The inputs that matter are the unopened keys and those whose value is some $ak_u$. Apply K1 to this set, with Lemma 3′(ii) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) for the classical queries. $\square$

*The level that we need.* The inverter of Theorem A must simulate $2^{94}$ signatures, which takes about $2^{111}$ classical units. So at $T=2^{64.4}$ we assume that no program of class X with that much classical work and $2^{65.4}$ quantum queries inverts one of $2^{30}$ keys. Section 3 shows why the class matters. Generically such a program would succeed with probability at most $2^{-92}$. But a bare claim of 128 bits for one key says nothing here, since (i) multiplies $2^{111}/2^{128}$ by $2^{30}$. If $\mathrm{OW}(U)$ itself is granted at time$`/2^c`$, the constant term is $2^{111-c}$. The classical figure is then 126.7 bits for $c=128$ and 128.1 for $c=132$, against 128.2 at the generic value.

*What pseudorandomness gives.* Parts (i) and (i′) bound one-wayness by pseudorandomness. These bounds cannot be arbitrarily small, for a reason that [Bernstein and Lange](https://eprint.iacr.org/2012/318) explain. Even a function drawn at random, once it is fixed, has a slightly biased first output bit over its $2^\kappa$ keys. Testing that bit has advantage about $0.4\cdot2^{-\kappa/2}$, and $S$ bits of precomputed advice raise this to $0.4\sqrt{S/2^\kappa}$. With $U$ keys to look at, both grow by $\sqrt U$. Nothing about the function enters but the length of its key. At 256 bits, (i) can give nothing below $2^{-98.3}$, and (i′) nothing below about $2^{-112}$.

These limits are low enough for us. Take the bound on $\mathrm{PRF}$ for a random oracle (K3a) and add the bias. Suppose that the real $\mathrm{PRF}$ is at most a small multiple of this, on the inverter's budget and with no advice. Then [we compute](../../code/signing/preimage-proof-signature/bounds.py) that Theorem A, through (i), keeps the bits of the opening table and its constant term of $2^{-76.9}$. But this too asks more than a 128-bit claim.

The registry design's PRF assumption allows advice. At $S=2^{111}$ bits, as many as the inverter has steps, the two limits become $2^{-42.8}$ and $2^{-56.5}$, which would raise the constant term. And our oracle lemmas give no upper bound against advice at all. So we assume one-wayness directly, rather than derive it from that assumption.

## 3. Theorem A

The bound has three kinds of term besides one-wayness and extraction. First, the attacker might notice that the signers have moved to a private oracle. It could guess a mask secret or mask key, with probability $e_c$ per query, or an unopened leaf, with probability $e_z$. Or it could query an input before a signer does, which $P$ measures:

```math
\sqrt{e_c}=2^{-\kappa'/2}+\sqrt{UBp},\qquad e_z=N_r2^{-\min(512,\,n+128)},\qquad\sqrt P=\sqrt p\,(1+2^{-57}h),
```

```math
\Delta=2\sqrt{DT}\,(\sqrt{e_c}+\sqrt{e_z})+2\sqrt{TN_rP}.
```

Second, it might hit an honest digest, which gives the terms in $Np$. Third, there are classical accidents, such as two runs that share an input:

```math
\begin{aligned}\mathrm{bad}={}&\mathrm{fr}+T_c(e_c+e_z+N_rp)+(UB)^2p+N_rq_mp/2\\&+N_r^2(2^{-512}N_{\mathrm{pos}}+2^{-115}hp)+d_Q+40N_r\exp(-2^{51})+\exp(-256).\end{aligned}
```

Class X lets a machine keep *banks*: private random oracles, whose database it can measure at the end. Our inverter uses two more than the attacker, and a 5-bit register to select among its oracles.

**Theorem A (unforgeability).** Take $`\mathrm{AP}^*`$ in model M′, with conforming builds, each key under H0 or H1, and no faults. For every attacker $\mathcal A$ in class X with budget $(T,D,T_c)$ there is an inverter $\mathcal B$ in class X, with budget $`(c_{\mathcal B}T,\,7D+1,\,T_{c,\mathcal B})`$ as given after the proof. It runs $\mathcal A$ once, and needs no advice of its own. It opens key $u$ only at $\mathrm{Corrupt}(u)$ or after $\mathcal A$ stops, and opens none if $\mathcal A$ is a program that never requests Corrupt. Here, as in the proof, the request that takes a key past $q$ runs counts as Corrupt.

(a) For every event $\mathrm{Ev}$ on messages and keys,

```math
\left|\Pr\nolimits_{\mathrm{SIG}}[\mathrm{Ev}]-\Pr\nolimits_{\mathcal B}[\mathrm{Ev}]\right|\le\Delta+\mathrm{bad}+\Pr[\text{two public keys are equal}].
```

(b) With $\mu$ from Lemma C and $\mathrm{ks}$ from Lemma F,

```math
\sqrt{\mathrm{Adv}_{\mathrm{SIG}}}\le\Delta+\sqrt{\mathrm{OW}(\mathcal B)+e^\mu\,\mathrm{ks}+(2\sqrt{DT}+\sqrt{T_c})^2Np+3T_bNp+2T_cp+\mathrm{bad}}.
```

For a classical attacker, $\mathcal B$ has time $`2T+T_{c,\mathcal B}`$, and

```math
\mathrm{Adv}_{\mathrm{SIG}}\le\mathrm{OW}(\mathcal B)+e^\mu(T_b\varepsilon+T_b^2p/2)+4T_bNp+T(e_c+e_z+N_rp)+\mathrm{bad}.
```

With one-wayness at its generic value, [we compute](../../code/signing/preimage-proof-signature/bounds.py) the opening table's first two rows from this. The first is unchanged with up to $2^{118}$ names, or with $T_c$ up to $2^{102}$. The constant term is $2^{-97.9}$ for a single verification and grows like $2T_c\varepsilon$, to $2^{-76.9}$ at $T_c=2^{52}$ and $2^{-26.9}$ at $2^{102}$. The term $\mathrm{OW}(\mathcal B)$ alone would allow 110.5 quantum bits. It is the only one that needs a bound on the attacker's time: against an attacker limited only in its queries it is 1, and just part (a) and the extraction error remain.

The proof moves the signers to a private oracle in three passes, simulates them there without their keys, and then extracts. Each pass uses the closed-points lemma K3. The challenger *closes* a set $\mathrm{Cl}$ of inputs and answers its own calls there from the private oracle. It may later *release* some of them, a set $\mathrm{Rel}$, and everyone's queries to those are then routed to the private oracle too. All other queries go to the original oracle $H$. We call the result the *ideal run* $R_0$.

Suppose that, given the attacker's view, any one input is closed and unreleased with probability at most $e$. Then sets closed at the start cost $2\sqrt{DTe}$ in amplitude. A signer's inputs are only known during the game, and for those we use Lemma K3c of [the page on atomic runs](../quantum-proofs/closing-atomic-runs.md). If each run closes its inputs in layers, and layer $j$ holds any given input with probability at most $p_j$, then $N_r$ runs add $2\sqrt{TN_rP}$ for any $\sqrt P\ge\sum_j\sqrt{p_j}$. The square root on $N_r$ is what makes $2^{94}$ runs affordable.

*Proof.* The passes chain as in Theorem 1 of [the device bound](device-authority-quantum.md). The challenger halts at the start if two public keys are equal, which wins for $\mathcal B$. Under H0, a request that agrees with an earlier run in $(u,\text{parameter set},bh,m,rnd)$ asks for the same function of the same inputs. So the challenger treats it as a repeat, with no new name, and FR cannot fail. Under H1 the challenger halts when FR fails. That is a test on messages, and fewer than $N_rq_m/2$ pairs of runs share a key and a message, so it costs $\mathrm{fr}$ in every hybrid. Fix squeeze functions that satisfy Lemma Q.

*Pass c1: mask keys.* In this pass and the next, we count the rest of the oracle, purified, and the signers' calls to it as part of the attacker, which gets every $ask$ and the outputs of the pass. Everything is closed at the start, and $\mathrm{Corrupt}(u)$ releases what belongs to $u$.

Close all inputs $(cn_u;ak_u\Vert\cdot)$ at the tweaks for $kc$. No $cn$ occurs in a message or an open input. A query names one $ak$, so it hits with probability $2^{-\kappa'}$. In $R_0$ a mask key is unread before its first use. So the $j$-th new (parameter set, $bh$) of a key can take a value drawn at the start, however $bh$ was made.

*Pass c2: masks.* Close the mask cells under all $UB$ of those values. A mask key is used only as a key, so a query hits with probability at most $UBp$. Halt on two equal mask keys or, in either pass, on a classical query in $\mathrm{Cl}\setminus\mathrm{Rel}$. By FR, a run's cells are unread until it is requested or its key is corrupted. So each new run takes the fresh masks of its name. From here on, only the order of nonces reads $rnd$.

*Pass z: the proofs.* Each run closes one layer per class, from the bottom up. A grinding layer holds its input with every nonce, so the signer never queries $H$. At the end the run releases everything but the chains of its unopened leaves, which $\mathrm{Corrupt}(u)$ releases. Halt if a layer meets $\mathrm{Cl}$ or an input that $\mathcal C$ has queried, if no nonce passes, or if a classical query lies in $\mathrm{Cl}\setminus\mathrm{Rel}$. The challenger's own queries can then never be closed, so K3c counts only $T$ entries. In $R_0$ the answers are drawn in advance for each (name, position, try), and an input is routed to the first name that released it.

We first bound the $p_j$. Answers are independent of masks. Leaf call 0 holds 12 uniform words, and every other tree input holds at least 512 bits of fresh digests and uniform words. The input at $s$ holds a fresh state, so $p_j=p$ there. Above $s$, the state takes any one value with probability at most $2^{g+1}p\le2^{13}p$, and two more words are uniform given all answers, by A2 and Lemma Z. This gives $P$. Two runs overlap with probability at most $\sum p_j$ over the positions, and there are $N_r^2/2$ pairs. At $s$, only the $N_rq_m/2$ pairs with the same $(ak,m)$ count. A run meets one of the challenger's queries with probability at most $T_cp$.

It remains to bound a guess at an unopened leaf (S2). Condition on every $ask$, on all answers but those of leaf calls 0 and 1, and on the attacker's view. No test, nonce order or output reads those two digests at an unopened point $x$. The masks of an uncorrupted name are then uniform among those that give its output. So rows 0 to 15 at $x$ are uniform by Lemma Z, as are the two inner digests. The first leaf call holds rows 0 to 7, or 512 bits, and the last holds a digest and the other eight rows. The middle one holds a digest and $G(x)=(Y(x)+\sum_l\mathrm{eq}(u,l)W_l(x))/\lambda$, where $W_l$ is row $l$ and $u=(u_0,\dots,u_3)$. That is uniform in $E$, as $u_0\notin K$. The tests in $R_0$ read only released data, and each tweak has at most $N_r$ such inputs, which gives $e_z$. So the leaves need no salt.

*No witness.* In $R_0$ a run's output, released inputs and nonces are functions of $(ak,b,m,rnd)$, the answers and the view. So $\mathcal B$ runs the generator of $rnd$ under H1, samples the view by Lemma Z, and finds the nonces with the build's programs. At $\mathrm{Corrupt}(u)$ it opens $ask_u$, and draws each run's masks uniformly from the affine space of those that fit. It then fills in the mask keys, the mask cells (by the inverse of the build's bijection) and the leaf chains. This has exactly the distribution of $R_0$, which proves (a).

*Extraction.* A forger may reuse subtrees of honest signatures, and those are not in the database of $H$. So we must teach the walk to read them. Let $w^+$ be every $ask$, with the masks and answers of all $N$ names, used or not. It is independent of $H$. A name has one list of tests and its answers go by try, so $w^+$ fixes its challenges, its set $J$ of opened points and its tree inputs. None of these reads $rnd$, $bh$ or, by A1, $m$. Let $\mathrm{Hon}(b)$ be the at most $N$ digests of the names at position $b$, taking the accepted try where there is grinding. Given $w^+$, the attacker, challenger and routing together are a run of the game KS on $H$.

Fix a selection $\sigma$ on the tree positions, and change the walk as follows. A tree slot whose value is in $\mathrm{Hon}$ is not looked up in $\mathrm{Db}$. It is read from the name that $\sigma$ picks, whose slots are again in $\mathrm{Hon}$. As before, a column that the walk cannot resolve is *zeroed*, and for Lemma RBR it is then an ordinary column of zeros. Column $x$ is now also zeroed if one of its leaf calls is read from a name of the key under attack, the one in $rd$, and $x$ is outside that name's $J$. Reading those columns would take the key that we are trying to find. Since the walk itself says which key that is, $\mathcal B$ never has to guess it.

The prefix $rd^\sigma(z)$ is defined once the transcript positions from $z$ down to $s$ are resolved. Whether a slot refers to $\mathrm{Db}$ depends only on its input, and the prefix is a function of the entries found and of constants. Every prefix has a bad set of density at most $\varepsilon$, and the event $\mathrm{Bad}^\sigma$, that $\mathrm{CL}$ or some $g_z$ holds, does not read the challenger's history. So the flip bound of Theorem 1, the class order of Theorem 3 and the conditions S7 hold as in [the one-layer analysis](../quantum-proofs/one-layer-fold-quantum.md). An honest value is never a match in $\mathrm{Db}$ and never a $z$, so it adds nothing to $T$. Lemma F gives $\Pr[\mathrm{Bad}^\sigma]\le\mathrm{ks}$, and by Lemma C some $\mathrm{Bad}^\sigma$ holds with probability at most $`e^\mu\,\mathrm{ks}`$.

Let B3 be the event that $H$ answers a query of $\mathcal C$ with a digest in $\mathrm{Hon}$. This is a search for fixed targets of density $Np$. K2, with Lemma 3′(ii) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), bounds it by $(2\sqrt{DT}+\sqrt{T_c})^2Np$.

*Reading out the key.* Measure $\mathrm{Db}$ once, at the end. By K4e it holds every pair that $\mathcal C$ got from $H$, except with probability $2T_cp$. Assume that it does, that there is a forgery on $`(ak_u,m^*)`$, and that neither B3 nor any $\mathrm{Bad}^\sigma$ holds.

The verifier's call at $s$ is not in $\mathrm{Rel}$, because released inputs there carry signed pairs and public keys are distinct. Nor is any call above it: the key of the first such call would be both an honest digest and an answer of $H$, which is B3. A tree call is answered either by $H$ or by a released name. In the first case its digest is not in $\mathrm{Hon}$, so its parent is not in $\mathrm{Rel}$, and the walk finds it as the only match. In the second, let $\sigma$ pick that name, as it may since $V^\circ$ visits each position once. A released leaf was opened or belongs to a corrupted key, so it is not zeroed. Thus $rd^\sigma$ has the verifier's messages and columns, and by Fact 0 and Lemma RBR, $\mathcal E$ returns a preimage of $ak_u$.

Elsewhere, let $\sigma$ prefer names that were used. To compute $rd^\sigma$, the inverter opens the other keys whose names the walk meets, at most $`N_{\mathrm{pos}}`$ of them, and samples their masks. It never needs $ask_u$. (For a program $\mathcal A$ that never requests Corrupt, take throughout the walk that zeroes the unopened columns of every name. It too is fixed in advance, and it opens no key.) It goes wrong only if a slot in $\mathrm{Db}$ equals a digest of an unused name. Nothing in $R_0$ reads those digests, and an entry has at most three slots, so this costs $3T_bNp$. That proves (b).

For a classical attacker the hybrids are identical until a bad event, and we sum the probabilities that each query causes one. A query has one position, so in pass z it can meet only one layer of a later run, with probability at most $p$. $\square$

### The inverter's cost

One bank stands for $H$, and the other supplies the answers of $R_0$. The inverter must route queries that arrive in superposition, through a table of about $2^{106.4}$ honest inputs. One entry can stand for many inputs, such as a grinding input with every nonce. So the router masks off the input's free field (the tweak says which words), looks up what remains, and rewrites a released input as (name, free field) for the second bank. In parallel it XORs into the answer a correction stored at the whole input, which programs the mask keys and mask cells of corrupted keys.

This takes three rounds, the query takes one, and undoing the rewriting takes three more. For inputs of $a$ bits, we count

```math
c_{\mathcal B}=1+\frac{9a+n+110}{g_u},\qquad T_{c,\mathcal B}=2T_c+w(N_r+N_{\mathrm{pos}})+2^{10}UB+2^{22}.
```

With $a=826$, this gives $`c_{\mathcal B}=1.95`$. The factor $w$ is the cost of one run, including the build's programs and the generator of H1, at 1.4 times the mean number of nonce tries. [Counting queries and field products](../../code/signing/preimage-proof-signature/sets.py), we estimate $2^{15.2}$ units to simulate a run, and $2^{16.9}$ if its key is later corrupted and the run has to be filled in. We allow $w=2^{17}$, so $`T_{c,\mathcal B}\approx2^{111}`$. The total number of nonce tries passes 1.4 times its mean plus $2^{22}$ with probability below $\exp(-256)$, the last term of $\mathrm{bad}$. For the wider profiles P2 and PD of Section 5 we take $a=1{,}338$ and $w=2^{21}$, and $`c_{\mathcal B}`$ is 2.53.

These are costs in class X, where a query to a bank is one unit and memory can be read in superposition. They do not count the gates needed to simulate either. With plain gates, Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) records $T_b$ queries to a bank in about $(11a+n+20)T_b^2$ gates. At $T=2^{64.4}$ that is $2^{129}$ units, more than the $2^{113}$ queries that find one of the keys with that memory (Section 5). Without the memory, the router would also scan its whole table in every round. At $D=T$ that takes over $2^{170}$ gates, while Grover's search finds a given key in about $2^{128}$ calls to $f$. So we need one-wayness against class X, with its banks and its memory, and these simulations do not derive it from one-wayness against plain circuits.

### The original prover

The prover on [the signature's page](one-call-device-signatures.md) differs from $`\mathrm{AP}^*`$ in a few ways. It does not interleave as in A2, its mask cells have 64 bytes, and its tweaks are laid out differently. What matters most is that it absorbs $ak\Vert m$ first, in *call 0*. Anyone can predict that input, so it cannot move to the private oracle. And two messages that collide there share their signatures, so one hash collision gives a forgery for our original scheme. Under A1, the attacker would have to hit a fixed target instead.

**Proposition B (the original prover).** Take that prover with $t=23$, 24 or 26, giving up after $2^{g+7}$ tries, without faults, and with a random oracle at all its tweaks but that of $f$. Let each key be under H1, or under H0 if the build identifier obeys the build rule. Let the keys come from at most $U$ seeds, which are used nowhere else and are corrupted whole. Suppose that nothing else uses its tweaks, or its $f$, which is the block $M_0$ at tweak 0 under any key. In Theorem A, double $\sqrt P$, add $\sqrt{Up}$ to $\sqrt{e_c}$, and add $(UB)^2p+N_r^2p+2N_rp$ to $\mathrm{bad}$.

(i) The quantum bound (b) then holds with $`c_{\mathcal B}<2`$ and with $\mathrm{ks}$ replaced by

```math
\mathrm{ks}'=\mathrm{cl}+\mu_0+\left(a+\sqrt{3pN_rT_b\mu_0}\right)^2,
```

where $\mu_0$ is from Lemma P, and $a$ is the term of Lemma F with the first form of $r$, not the input length $a$ of the inverter's cost.

(ii) The classical bound holds with $T_bN_rp$ added.

*Proof.* The prover's tests contain A3. By the definition of good challenges in Section B of [the signature's page](one-call-device-signatures.md), it tests that $u_0\notin K$, that $u_1$, $u_2$, $u_3$ and $\lambda$ are nonzero, that one weight on zone coefficient 8 stays nonzero after each fold, and that $`u_2u_3\,\mathrm{Dl}(\lambda)\ne0`$. By inspection, its tweaks are distinct. Without faults the gate and the trace check pass, whatever the oracle answers at the gate's tweaks. Those tweaks serve nothing else, so we drop these calls, whichever secrets key them. A pass before c1 closes the inputs keyed by seeds, like pass 1 of [the device bound](device-authority-quantum.md). Without A2, two calls hold only a state and $`\Omega^*`$, and each has $p_j=p$.

Call 0 is never closed. The challenger marks it and queries $H$, once for each (parameter set, $ak$, $m$). In $R_0$ no challenge or tree input reads the answer. Count the cap's calls as transcript positions, and add to $g_z$ the condition that the walk ends at an unmarked call 0. Marking only shrinks this event, and it keeps the form that Lemma F needs. No $z$ lies at position 0, so sums over $z$ still have $T_b$ terms.

At a signer's query $x$, the event is either empty or says that $x$ avoids the digest of one unmarked match $x'$. So the squared error is at most $`3p\Vert c_{xx'}1_z\psi\Vert^2`$, where $1_z$ says that $z\in\mathrm{Db}$. Each pair occurs once on a branch, so $N_r$ groups and Lemma P(ii) give the new term beside $a$. In reading out the key, a second match at call 0 is one of the events $`c_{xx'}`$. So is a call 1 in $\mathrm{Rel}$, once that signer's pair is added to the verifier's. $\square$

With one-wayness at its generic value, [we compute](../../code/signing/preimage-proof-signature/bounds.py) the same bits as for Theorem A, with XOR queries, up to $T_c=2^{77}$. The constant term is larger: $2^{-67.9}$ at $T_c=2^{52}$, and about $2^{-24}$ at $2^{77}$. By $T_c=2^{86}$ the quantum bound is vacuous. The proposition is also for the signature on its own. In the registry design, this prover's $f$ would share family 0 with the ledger's hashes, against the last hypothesis, so Corollary C does not cover it.

## 4. Inside a circuit: one more use of the heuristic

In a shielded payment the signature is a witness, and the wallet's circuit verifies it with the real BLAKE3. So a thief has to forge for the real hash, while Theorem A is about an oracle. The random-oracle heuristic has to bridge the two. The registry design already uses it once for each level of its proofs, and we now add one use below them all. It asks more than the others do, because this oracle is called on the devices' secrets.

### The tower's games

Wallets prove their payments at level 0, and merge proofs at levels 1 to $L\le14$ verify lower proofs. [The tower theorem](../recursion/tower-theorem.md) takes this stack apart from the top, and we follow [its quantum form](../quantum-proofs/tower-quantum-theorem.md). The remarks N2 to N4 are on the first page, and conditions (b1) to (b4) and (c1) to (c5) are on the second.

The challenger, or *core*, runs the honest devices, and everyone else is part of the attacker. To win the game $G_l^+$, the attacker shows a chain on which a bad event $W$ occurs, with accepted proofs of level at most $l$. It also wins with a *break*: a hash collision, a merge that folds a false claim into a true one (FOLD), or the simulation trapdoor. That trapdoor is a hash preimage of a public constant. Nobody generates it, and whoever found it could forge proofs.

The heuristic $`\mathrm{IH}_l`$ says that an attack on $G_l^+$ has a *counterpart*, as cheap and at most $\delta_l$ less successful, when the hash of level $l$ is an oracle. If the circuits are correct (assumption FC), extraction turns the counterpart into an attack on $`G_{l-1}^+`$. The descent ends in the *bottom game* $`G_{-1}^+`$, where the attacker hands over its witnesses. To count bits there, a last heuristic IM moves to model M.

There is one game for each event, and we sort the events into two groups.

- The *authority events* depend on signatures. In V3(a), V3(d), V6 and V7, an honest account is used without approval, or loses more than its device showed, or pays someone else. V4 is *burning*, where an honest note is listed as spent though no approved payment spent it. We take V7 without the keys of the transparent pool, Zcash's public coins.
- The *supply events* do not. V1 and V2 create value or spend a note twice. With them we put a fee above the approved cap (V3(b)), a repeated transaction (V3(c)), and an approved payment that does not spend what the device saw (V5). For V3(c) we assume X1, that a transparent input is spent at most once.

### The new hypothesis

Let $`\mathcal C_{\mathrm{AP}}`$ be the tower's core $`\mathcal C_{\mathrm{int}}`$ with our signers in its devices. The tower's condition (c2) says that a core only calls the hash, and never looks at its code. But our signer proves a statement about that code, so we must relax the condition.

**(c2′)** The core has instructions to call $h$ outside the tower's own tweaks (families 5 to 8 and the agg chain). It has one instruction that gives the trace of $f(k)$, and the fixed programs Prove and $V^\circ$, which hold the wiring and constants of $f$. It depends on the code of $h$ in no other way.

This core meets (c1), (c2′), (c3) and (c5). We keep the game's caps (c4), among them $2^{66}$ runs in all. The cap $l_V$ now counts calls in family 11 outside signing. The devices run $`\mathrm{AP}^*`$ on conforming builds, of $B'$ kinds listed before the game and at most $B$ values of (parameter set, $bh$) per key, and each key is under H0 or H1. Let $`G_{-1}^+[O]`$ be the bottom game with family 11 replaced by one random function, for the attacker, the signers and every verifier.

**Hypothesis $`\mathrm{IH}_{-1}(Z;\mathcal C_{\mathrm{AP}},W;T,D,T_c;\delta_{-1})`$.** Every machine of class $Z$ with budget $(T,D,T_c)$ that plays $`G_{-1}^+`$ has a counterpart of the same class and budget that plays $`G_{-1}^+[O]`$, with an advantage lower by at most $`\delta_{-1}`$.

We take class X, and read "every machine" as every one that someone can exhibit, with a counterpart that can then be exhibited too. The inverter in Corollary C runs that counterpart, and our assumption on $f$ allows no advice. The hypothesis differs from those above it in two ways.

1. **The core calls the oracle on secrets.** At the higher levels the core never touches the oracle, and a reduction just relays its messages. Here the tower's extraction theorem does not apply, and Theorem A takes its place.
2. **The counterpart cannot be made by rerouting.** The attacker contains the honest wallets. If we just send family 11 to the oracle, the devices sign with the oracle while the wallets' circuits still verify with $h$, and every wallet aborts. Merge proofs cause the same trouble (N2), but here it arises even at $L=0$. It also forces the order: level 0 must be removed first.

The hypertree meets the same difficulty under IM. But it has another route, since Theorem 7 of [its page](ladder-hypertree-signatures.md) reduces forgery to properties of the real hash, for static corruption. We have no such route for our signature.

Like the other $`\mathrm{IH}_l`$, the hypothesis is close to the conclusion (N3). If the bottom game is hard, it holds with a counterpart that does nothing. Conversely, with one-wayness and the other hypotheses of Corollary C, it makes the bottom game hard, up to that corollary's error terms. So the corollary is evidence, and what it adds is that the game is hard with an oracle. The hypothesis does ask less than unforgeability with the real hash, since the game reaches only forgeries on digests of payments and certificates.

A signer that makes proofs could also spoil the higher levels. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction can fail beside a signing oracle, and unforgeability does not prevent it. Two kinds of signer must be excluded: one that adds a level-0 proof to its output (N4), and one that takes its challenges from the host's messages. Ours is neither. It never calls the tower's tweaks, it sends one output, and $m$ enters only the call $s$, the mask cells and the order of nonces. This rules out the two signers by their form, and $`\mathrm{IH}_l`$ remains an assumption.

[Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir through a relation that evaluates the challenge hash. Our relation is one compression with constant tweak, length, flags and block, committed before any challenge, so no valid trace evaluates family 11. We have not proved that this puts it outside their setting.

### The bottom game

Game SIG treats signing as one step. A real device has little memory, so it reads a payment in pieces, shows them, and signs only after a press. We need such a session to act as one *atomic* call.

**Assumption AR (atomic review).** Parts (i) to (iii) of Assumption R, in Section 3 of [the device bound](device-authority-quantum.md), hold for devices with our signer, with $ask$, $cn$, $kc$, the masks and the trace among the secrets. In particular, barring a hash collision, a session's screens, approvals, uses of keys and outputs are a prefix of those of the atomic call on the data first read. Its other messages, and the point at which it is cut, are computed from earlier messages, handed-out values and the answers of the key calls made so far.

The design's own rules give this. Under rule D0 of [the specification](../systems/registry-specification.md), a device reads each item once, counts a press only under the page that it approves, and uses secrets only in *key calls*, such as Gen and Sign.

**Lemma AR.** Let the devices follow rules D0 to D6 of the specification, with the additions in Section 7 of the device bound (A6 in place of R3), and make no faults. Let Gen and Sign be those of $`\mathrm{AP}^*`$ on conforming builds, with both passes and all checks of A8 inside Sign. Let $rnd$ be fixed when Sign starts, either computed from the request and $ak$, or drawn after the approval and handed to the attacker. The specification's further rules for a device without state are not assumed. Then AR holds, for a host that does not see how long the device computes.

*Proof.* Lemma (atomic calls) in Section 8 of the specification assumes D0 to D6 and no other rule. It uses of a key call only that its result is a function of the seed and of arguments that are known without the secrets. Count $rnd$ as one more argument of Sign, as that lemma counts a fault. A drawn $rnd$ comes after every read, and enters only Sign and the send that hands it out. So for each of its values we may take it as a constant of the program, which is then deterministic, and in which $rnd$ is open in the sense of D0(e). Assumption R takes the atomic call on the same randomness, and counts a drawn $rnd$ among the values handed out. The lemma then gives the clauses on prefixes and approvals, and shows that all other messages and the end of a session follow from the attacker's choices and the results of key calls. Nothing is read twice, so the clauses of Assumption R on chains and sweeps are empty. By D0(d) no read follows the approval, which is what A6 asks. The values $ask$, $cn$, $kc$, the masks and the trace occur only inside Gen and Sign. Without faults the checks of A8 pass, so Sign ends early only at the limit on nonce tries. The first pass meets that limit, and the device sends nothing. Whether it does follows from the accepted nonces of the whole run, which game SIG finishes before it cuts the output, and from the build's order of trying them. $\square$

What remains assumed is that the firmware and hardware carry out these rules, that timing gives no secret away, and that a push which begins after the dwell of D0(c) is meant for the page then shown. With $rnd=ak$ the signer is deterministic, as the specification's rules for a device without state ask, and it relies on H0 alone. A drawn $rnd$ departs from those rules, which Lemma AR does not use. For a device that parks data with the host and reads them back, Section 8 of the device bound gives a review rule, and proves AR from it in the same model, if the device conforms to the specification's call and runs a conforming build under A6 to A8. That page leaves open whether the calls can be written for such a device so that they meet the rule, and for it AR remains a hypothesis. Our bounds on authority events also need the additions in Section 7 of that page.

We also take over the tower's conditions. Conditions (b1) to (b3) concern the ledger's constants, its hash encodings and the game's final check. They give an oracle of its own to each hash used outside circuits: BLAKE2b (B2), H2, and the hash G that wallets use to deliver notes. If B2 shares its compression function with $h$, as it may in the wide profiles of Section 5, only V1 and V2 are covered. Condition (b4) concerns the devices. It excludes faults, and counts a key as honest only if it has the alg of its leaf and its device is never corrupted. We read it with these changes:

- Our signature takes the hypertree's place, so there is no key $km$, no named key and no cache. The cap per key counts runs, and the attacker learns $rnd$.
- A6 and FR replace rule R3, and devices obey the two rules of the typeless step.
- Assumption AR replaces rule R7. Giving up at the limit on nonce tries is part of Sign.

Three more events appear. COL is a collision, or a zero digest, among the calls that the core and final check make to the ledger's hashes (families 0, 3 and 4, and the hashes B2, H2 and G), with long inputs in the device bound's format LC. Hit is a collision between *tile keys*, the values under which spent notes are listed, or a tile key of all zeros or all ones. BlobForge is that a device accepts a sealed blob that it never issued. An event's name also stands for its probability.

**Lemma BG (bottom game).** Take $`G_{-1}^+`$ with the core $`\mathcal C_{\mathrm{AP}}`$, under (c4), (b1) to (b3) and X1. For (b) and (c), assume also (b4) as read above.

(a) A win for a supply event implies FOLD or COL. This uses no secret of the core, and uses X1 only for V3(c).

(b) A win for an authority event implies FOLD, COL, Forge, BlobForge or, for V4, Hit.

(c) Let H2 and the seed's other uses (XK) be oracles. Then the modular form of Section 1 holds, also in $`G_{-1}^+[O]`$, with $e_2'=U_d2^{-\kappa}$ for the cap $U_d$ on derived keys.

(d) Take model M, with families 11 and 12 fixed to any functions. Let $\mathrm{kap}$ and $\mathrm{col}$ be the bounds of the quantum tower theorem's Lemmas 3 and 3C. Let $p_a$ be $p$ for the ledger's digests, and $l'$ the cap $l_C$ on the core's calls, plus the cap $l_M$ on mining in the wide profiles. Then

```math
\mathrm{COL}\le\mathrm{col}(T,D,T_c+l';\,p_a,\,p_a),\qquad\mathrm{Hit}\le\mathrm{col}(T,D,T_c+l';\,182p_a,\,364p_a),
```

and $\mathrm{FOLD}\le\mathrm{kap}(T,D,T_c+2^{14})$. This last is taken with $63/|\mathbb F|$ for $\varepsilon$, where $\mathbb F$ is the fold's field, with $\max(p,p_a)$ for $p$, and with $2^{22}$ for $c_N$. At $L=0$ there is no FOLD.

*Proof.* We follow Section 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), and check where the signer enters. A valid break is FOLD or, by its Proposition (breaks), implies COL. For other wins, (a) and (b) are its Proposition (events). Both are implications between recorded evaluations, true for every value of every function, and (a) holds for any core. For (b), calls are atomic outside COL by AR, honest keys are sound by their definition and the caps, and Forge is read for $V^\circ$. That proposition asks for keys that show their type. But it reads types only in its step for V6 and V3(a), through which the other events pass, and there the typeless step serves.

Part (c) is the modular clause of its Lemma (device join). That lemma uses typed keys only to meet the hypotheses of Proposition (events), where the typeless step serves as in (b). By A4 and A6, $sk$ enters only key generation and signing, whose calls lie in families 11 and 12 and so avoid H2, XK and the hashes of COL. The key $ak$ is not a digest of a longer one, equal keys are charged to OW, and an interrupted output is a prefix, as in SIG. The reduction closes inputs of H2 and XK only, so the other functions do not matter. If the attacker holds the keys that seal contacts, BlobForge leaves contacts out, and (b) stands because no event reads a contact.

Part (d) is the proof of Proposition (breaks). By (c2′) and A4, the core never calls the fold's hashes, reaches the ledger's by calls only, and depends on the code of $h$ only in family 12, which is fixed. $\square$

### Spend authority and supply integrity

Write $\mathsf K$ for the sum of the extraction errors at levels 0 to $L$, from Theorem 5 of the quantum tower theorem. Terms of the bottom game are taken at the budget $`(T,D+L+1,T_c^*)`$ with which that theorem arrives there, and so is $`\mathrm{IH}_{-1}`$. The terms FOLD, COL and Hit are the probabilities of those events in $`G_{-1}^+[O]`$, which Lemma BG(d) bounds in model M. Here $`\mathrm{Adv}_{\mathrm{DEV}}`$ is the bound of the modular form, with $U_s=U=2^{30}$, $U'=U_d$, $V_b$ the cap on requests and $`l=T_c^*+l'+l_V`$. Its term $`\mathrm{Adv}_{\mathrm{SIG}}`$ is the bound of Theorem A for the forger of the modular form. The oracle terms count only that forger's queries in family 11, which are $T$ quantum and $`T_c^*+l_V`$ classical ones. The inverter in the term OW is charged for all of its work, the lookups and the running of the core included.

**Corollary C (spend authority).** Assume FC for circuits that contain $V^\circ$, and $`\mathrm{IH}_{-1},\dots,\mathrm{IH}_L`$ for the core $`\mathcal C_{\mathrm{AP}}`$, at the budgets that arise. Let H2 and XK be oracles in every game. (Otherwise, let $`G_{-1}^+[O]`$ replace them by oracles too, and read $`\mathrm{IH}_{-1}`$ for that game.) Assume all the conditions of Lemma BG, among them AR, X1, LC and the two rules of the typeless step, and no faults. Then for each authority event, an attacker in class X wins $G_L^+$ with probability at most

```math
\mathsf K+\sum_{l=-1}^L\delta_l+\mathrm{FOLD}+\mathrm{COL}+\mathrm{Adv}_{\mathrm{DEV}},
```

plus Hit for V4.

*Proof.* The tower's Theorems 4 and 5 use (c1), (c3), and of (c2) only that the core never calls the hash of level $l$. That holds by A4, so we reach $`G_{-1}^+`$, whose witnesses hold accepted runs of $V^\circ$. Apply $`\mathrm{IH}_{-1}`$. Lemma BG(b) holds for every value of every function, so it holds in $`G_{-1}^+[O]`$. Calls are atomic by AR, so Lemma BG(c) and Theorem A bound Forge and BlobForge. $\square$

To count bits we merge $`\mathrm{IH}_{-1}`$ and IM into one step, to model M′ with every family but 12 an oracle. One-wayness is then taken relative to those oracles, against an inverter that also runs the core and routes queries under corrupted seeds. It has up to $15+2$ banks, which its 5-bit register can select beside the design's hashes. A query goes to family 11 or to H2 and XK, never to both, so the two routers work in the same rounds. The second handles one block of cSHAKE256, with $a=1{,}088+58$ and answers of 512 bits, and the formula of Section 3 then gives $`c_{\mathcal B}=3.3`$ for the two together. We allow 4. The core's calls number at most $l_M+l_C+l_V+U_d<2^{83.1}$, so we let $`T_{c,\mathcal B}`$ grow by $2^{84}$, which leaves about a unit of other work for each call.

Supply integrity needs none of this. Even someone who holds every key should be unable to create money, so we may as well hand the keys over. Let $`\mathcal C_{\mathrm{pub}}`$ be $`\mathcal C_{\mathrm{AP}}`$, except that it sends the attacker each $sk$ as it is made. It still signs, as a free service like those of (c5). Let $\mathrm{IM}^\circ$ be IM with families 11 and 12 left concrete.

**Corollary C′ (supply integrity).** Assume FC, (b1) to (b3) with long inputs in the format LC, the caps (c4), X1 for V3(c), and $`\mathrm{IH}_0,\dots,\mathrm{IH}_L`$ for the core $`\mathcal C_{\mathrm{pub}}`$. Then each supply event has the bound of the quantum tower theorem, with no term for the signature and no $`\mathrm{IH}_{-1}`$. Under $\mathrm{IM}^\circ$ it has the same bits too.

*Proof.* An attack beside $`\mathcal C_{\mathrm{AP}}`$ is one beside $`\mathcal C_{\mathrm{pub}}`$. Sending keys is one more classical message, so that core still meets (c1), (c2′), (c3) and (c5). It never calls the hash of a level, so we descend as for Corollary C, and Lemma BG(a) uses no secret. The proof of part (d) applies to either core, for each fixed value of families 11 and 12. So these can stay concrete, and the core's calls to them are not counted. $\square$

This core meets only (c2′), but it traces $f$ only on keys that the attacker knows. Moving the signers into the attacker would not restore (c2), since the final check still runs $V^\circ$. It would also let each counterpart spend the signers' work. With $2^{66}$ runs of $2^{17}$ units, the tower's 85.2 bits through 15 levels at $D=2^{40}$ would fall to 79.3.

### Privacy

Theorem 3 of [the specification](../systems/registry-specification.md) proves privacy under its assumptions, for classical attackers and a signer with no cap on its searches. A build that gives up at a limit on nonce tries adds twice the probability that some run reaches it. The theorem uses unforgeability while the attacker is interacting with the wallets. So it needs $`\mathrm{IH}_{-1}`$ as well, for two further cores. Its remaining steps need only A6, since their reductions hold $sk$. A payment also reveals its alg, unless all payments use the same one.

We do not treat the first core, $`\mathcal C_{\mathrm{int}}^+`$. The second, $`\mathcal C_{\mathrm{sig}}`$, draws uniform keys, registers policies made of them, and on request signs a payment or certifies another of its own keys. Its event Vg is that a new note names a registered policy as its payer, though the core never signed for that part of the transaction. Let this core hold only keys of our scheme, and sign as the devices of $`\mathcal C_{\mathrm{AP}}`$ do, without faults and within the same caps, the cap per key counting runs. Let it meet (c1), (c2′) and (c3), and register only leaves of our alg. Given FC, (b1) to (b3) and $`\mathrm{IH}_{-1},\dots,\mathrm{IH}_L`$ for it, Vg has the bound of Corollary C with $`\mathrm{Adv}_{\mathrm{SIG}}`$ for $`\mathrm{Adv}_{\mathrm{DEV}}`$. To see this, descend as before. Outside COL, the specification's proof gives a registered leaf. Its keys and their certified delegates all belong to the core, so outside Forge the core did sign, whatever the keys' types.

### Can the reduction ask less of the oracle?

Our inverter *programs* the oracle: it signs without the keys, and arranges the hash's answers to fit. That is no concern of $`\mathrm{IH}_{-1}`$, which names a game and says nothing of reductions. Still, one may prefer a reduction that only watches, and we can have one by shortening the public key by a byte. A key then has about 256 *siblings*, other keys with the same image, and signatures do not show which one the signer holds. So a reduction can hold the keys and sign honestly, and the key that it extracts from a forger is probably a new one. This is the argument of Section F of [the hypertree's page](ladder-hypertree-signatures.md), with the same surplus of 8 bits. With all 256 bits public it fails, since about $1/e$ of a random function's keys have no sibling. For such length-preserving functions, [Bernstein and Hülsing](https://eprint.iacr.org/2019/492) get preimage resistance from second-preimage resistance by adding an assumption, decisional second-preimage resistance.

Let $f'$ be 248 bits of $f$. In the variant AP248, $ak$ is $f'(ask)$ followed by a fixed byte: zero, or the key's alg and type. The relation drops the other eight bits of $f$ from its linear constraints on the output, and no device ever outputs them. This costs no hash call, and Lemmas RBR and Z hold with $f'$ for $f$. In the second-preimage game SPR, the attacker gets $U$ uniform keys and must find a sibling of one. SIB is the probability that one of them has no sibling.

**Proposition D (no programming).** Take AP248 under the hypotheses of Theorem A. There is a machine $\mathcal B'$ in class X, with budget $`(T,D+1,T_{c,\mathcal B})`$, that holds all the keys and runs the real signers on a bank, with no routing or programming. The quantum bound (b) of Theorem A holds with $\mathrm{OW}(\mathcal B)$ replaced by

```math
2\left(\Delta+\sqrt{\mathrm{SPR}(\mathcal B')+\mathrm{bad}}\right)^2+2\,\mathrm{bad}+2T_b(e_z+N_rp)+\mathrm{SIB}+U^22^{-\kappa}.
```

*Proof.* Two equal images at the start are a win in SPR, or two equal keys. Otherwise, the run of $\mathcal B$ reads only $f'(ask_u)$ for the key under attack. Given that run, $ask_u$ is uniform among the preimages. So outside SIB, an extracted preimage differs from it with probability at least $1/2$.

Now we undo the passes. Let $\mathcal E^\circ$ extract as $\mathcal B$ does, but from the challenger's log, the true masks of the other keys (which have the same distribution), and $\mathrm{Db}$ outside the final $\mathrm{Cl}$. It finds the same key unless $\mathrm{Db}$ meets $\mathrm{Cl}$. A released cell of $H$ is untouched after its release, so these cost at most $T_bp$ per run. The unopened leaves cost $T_be_z$, by the bound of pass z at each corruption and at the end.

Consider the event that there is a forgery and $\mathcal E^\circ$ finds a sibling. It reads only registers and cells outside $\mathrm{Cl}$, so it commutes with the swap of closed cells in the proof of K3. If its probability before pass z is $x$, then in $R_0$ it is at most $b_z+(\Delta_z+\sqrt x)^2$, where $\Delta_z$ and $b_z$ are that pass's shares of $\Delta$ and $\mathrm{bad}$. In passes c2 and c1 the positions' cells are registers of the attacker, so the same step applies twice more, and the steps chain by $(u+\sqrt v)^2+b\le(u+\sqrt{v+b})^2$. That leads to the real run, which is $\mathcal B'$. $\square$

For a random function and a budget $(T,D,T_c)$, K2 and Lemma 3′(ii), used as for B3, give $\mathrm{SPR}\le(2\sqrt{DT}+\sqrt{T_c+1})^2U2^{-248}+U^22^{-249}$, whose last term is for equal images among the keys. SIB is about $Ue^{-256}$. If we assume these values for the real $f'$, the bits of Theorem A are unchanged. We know no efficient test of SIB for a fixed $f'$, and counting gives only $2^{-8}$ for each key, which is void for $2^{30}$ keys. The reduction still watches each party's queries, and $`\mathrm{IH}_{-1}`$ is still needed.

If keys have siblings, does every statistically witness-indistinguishable proof of knowledge that puts $ak\Vert m$ into each hash call give an unforgeable signature, by a reduction without programming? Some such condition on the message is needed. A proof that ignores the message can hide its witness and be knowledge sound, and yet it signs every message at once.

*Sketch: a core without secrets.* [The tag method](seed-device-proofs.md) should remove the first of our two differences, though not the second. Add a tag $`h_{t_y}(ask;m)`$ to the signature, and salt the leaves. Prove that either the tag is right, or the prover knows a preimage of a public string. A forger must then predict a pseudorandom tag or prove a wrong one, and proving a wrong one should be hard even for someone who holds every key. So $`\mathrm{IH}_{-1}`$ would be needed only for a core with no secrets. The price is to assume that the string has a preimage that nobody can find, and to rely on pseudorandomness against advice, with the limits of Section 2. The higher levels would keep the core $`\mathcal C_{\mathrm{AP}}`$, unless the tag went on chain.

## 5. Bits and parameter sets

The bounds in this section are for ideal hashes and, unless we say otherwise, XOR queries, with one-wayness at its generic value and the parameters of Section 1. [A script](../../code/signing/preimage-proof-signature/profiles.py) computes them. We begin at the design's profile P1, which has 256-bit digests and aims at about $2^{64}$ quantum queries.

### Which term sets the level

Here are the bits that six of Theorem A's terms would each allow alone.

| Term | Classical | Quantum, any depth | $D=2^{62}$ | $D=2^{40}$ |
|-|-:|-:|-:|-:|
| Lucky challenges, $\varepsilon$ | 129.9 | 64.4 | 66.9 | 88.9 |
| The rest of $\mathrm{ks}$: collisions and links | 128.4 | 85.3 | 90.4 | 101.4 |
| Honest digests, $Np$ | 149.9 | 74.9 | 87.9 | 109.9 |
| Mask keys, $e_c$ | 215.9 | 106.9 | 151.9 | 173.9 |
| One-wayness | 223.9 | 110.5 | 157.2 | 179.2 |
| Querying an input before a signer does, $P$ | 161.9 | 159.9 | 159.9 | 159.9 |

Against a quantum attacker, lucky challenges lead by ten bits or more. Even $2^{40}$ keys give the same totals. So the way to gain bits is to grind a little harder.

The tighter set of Section 1 does that, and has $\varepsilon\approx2^{-132}$. Verifying takes 266 hash calls in place of 258, and [we compute](../../code/signing/preimage-proof-signature/sets.py) 750 more for signing, on top of about 8,000. Keeping $t=23$ and grinding 12 bits in the last round gives the same error at 258 calls, for about 4,300 more in signing.

| Bound | Classical | Quantum, any depth | $D=2^{62}$ | $D=2^{40}$ | Constant term |
|-|-:|-:|-:|-:|-:|
| Theorem A | 128.2 | 64.4 | 66.9 | 88.9 | $2^{-76.9}$ |
| The same, where it reaches $1/2$ | 127.6 | 63.9 | 65.9 | 87.9 | |
| The sets with $t=24$ and $26$ and the default grinding | 128.2 | 64.4 | 66.9 | 88.9 | $2^{-76.9}$ |
| The tighter set | 128.4 | 65.4 | 68.9 | 90.9 | $2^{-78.9}$ |
| The hypertree | 127.9 | 62.9 | 63.9 | 85.9 | $2^{-75.9}$ |

With no limit on depth, Theorem A is a bit and a half above the hypertree. One bit comes from $\varepsilon\approx2^{-130}$, against the hypertree's 128-bit labels. The other half comes from the proofs, which have leading constants 2 and 4 for searches of the same kind. At the two limited depths, both gaps double.

The order can reverse under an extreme classical load. Let each of $2^{94}$ requests make a device verify $2^{16}$ signatures, which is load D of the device bound. Then $T_c=2^{118}$, and at $D=2^{40}$ our bound gives 83.0 bits against the hypertree's 85.8. Both bounds are weak there, with constant terms of $2^{-5.4}$ and $2^{-8.6}$.

### Through the tower

For Corollary C we take the tower's caps and $2^{40}$ wallet proofs, and suppose that the heuristics lose nothing. There are then $2^{66}$ runs, and $2^{77.3}$ classical queries in family 11. For $\mathsf K$ we use the sharper constants of [the one-layer analysis](../quantum-proofs/one-layer-fold-quantum.md), as the quantum tower theorem allows.

| Spend authority | Classical | Quantum, any depth | $D=2^{62}$ | $D=2^{40}$ | Constant term |
|-|-:|-:|-:|-:|-:|
| Wallet proofs only, $L=0$ | 127.5 | 64.3 | 66.6 | 88.1 | $2^{-51.5}$ |
| The same with the hypertree | | 62.9 | 63.9 | 85.8 | |
| All 15 levels, $L=14$ | 126.1 | 63.3 | 63.4 | 85.1 | $2^{-48.7}$ |
| The same with the hypertree | | 62.7 | 63.0 | 84.5 | |

Through 15 levels the tower's own errors exceed our signature's, and the choice of signature moves the bound by less than a bit. Burning has the same quantum figures, and 124.5 classical bits through 15 levels.

### How tight is the bound? A sketch

A generic search against our own signature attains $\varepsilon$. Commit to a false trace, and carry the error to step 8. The error after that step is quadratic in $\lambda$, and the forger can choose $\mathsf e_0$ and $\mathsf e_2$ so that it has two roots. The 64-bit nonce alone gives too few tries, but the same call absorbs $\mathsf e_0$, and for a fixed false $\mathsf e_2$ half of the values of $\mathsf e_0$ give two roots. Each try costs one hash call and wins with probability $2^{-130}$. Testing $\lambda$ takes a fixed $`\mathbb F_2`$-linear map, which our count of queries leaves out. Grover's search takes about $2^{65.7}$ queries, or $2^{69.3}$ and $2^{91.3}$ at our two depths. So Theorem A is within two and a half bits of an attack. Searching for one of the $2^{30}$ spend keys costs far more, about $2^{113}$ quantum queries.

Collisions can help a forger too. Two messages that collide in a plain or switch round leave all later challenges alone, but change the error. With $b$ such collisions the forger has $2^b$ errors to choose from after seeing $\lambda$, each with its own quadratic. A quadratic splits under one linear condition over $`\mathbb F_2`$ on the product of the two false parts of $\mathsf e_0$ and $\mathsf e_2$. So a few of them can all be given two roots, and the others have one on average. But both states of a collision must have the $g$ zero bits. Of $Q$ tries only $Q2^{-g}$ do, and they collide in the other $n-g$ bits once $Q$ is about $1.25\cdot2^{(n+g)/2}$. For the tighter set the best choice is one collision, in a switch round, which doubles the two roots. It [lowers the classical cost](../../code/signing/preimage-proof-signature/sets.py) only from $2^{132}$ to $1.25\cdot2^{130}+2^{131}=2^{131.7}$, and for the default set no collision pays.

### Wider sets

[The profiles P2 and PD](../quantum-proofs/quantum-oracle-kit.md) aim at $2^{128}$ quantum queries, P2 at any depth and PD at $D=2^{62}$. Grinding cannot take us that far, so the field $E$ must grow, and the digests with it. The hash calls are now to a wider compression function with room for 160 bytes beside the tweak. We cost it as BLAKE2b's, at about 3.1 BLAKE3 calls in a circuit ([the device bound](device-authority-quantum.md), Section 6). These sets are calculations, for the protocol with the following changes.

*PD.* The key map and the trace stay as they are. The field $E$ has degree 3 over $K$, so a pad takes three words and a zone has 15. The degree test has two rows $D_e$ over the field $F$ of degree 5, in which the 19 rows of the $W_l$ and $G$ make four. The challenge $\mu$ ranges over $2^{256}$ elements of $F$. A column has 29 words and takes two leaf calls, each with eight of the $W_l$.

*P2.* The key map is the wide function, on a block of words that are 0 or $2^{63}$, with the key in five words of its chaining value and constants in the other three. Its 24 half-rounds and initial state fill 100 of 128 slots, each of four 64-bit words, and so 32 rows with 16 data positions. Steps 2, 3, 5 and 7 take 7, 8, 9 and 5 rounds, the extra round of step 5 being over the top bit of the slot index. The field $E$ has degree 5, and each zone holds three pads. The 63 pads in use lie in rows 0 to 23, with a pad of weight 1 from step 6 at zone position 10. One row $D$, over the field $F$ of degree 13, tests the degree, and $\mu$ ranges over $2^{320}$ elements. A column has 50 words and takes four leaf calls, each with eight of the $W_l$. A squeeze gives $n$ bits, as in the other sets, and steps 0 and 9 take two squeezes each.

Rule A3 changes in two ways. First, the position with a pad of weight 1 (12 in PD, 10 in P2) takes the place of position 8. In P2 the test $u_2u_3\ne0$ and everything in the test on $\lambda$ also move up by one round: $u_3,u_4$ replace $u_2,u_3$, positions 7 and 9 replace 5 and 7, and $\alpha$ and $\alpha'$ are read after three and four folds. Second, put $V_0=K$ and $`V_{b+1}=V_b+u_bV_b`$. In place of the test on $u_0$, each challenge $u_b$ of step 7 before the last two must give $`V_{b+1}`$ the dimension $\min(2^{b+1},[E:K])$.

**Lemma W (wider sets).** Lemmas RBR, Q and Z hold for PD and P2, reading rows 0 to 31 for rows 0 to 15 in P2, and with the fractions of roots recounted: $\binom{N_l}{k'+1}\prod_e(d_e/|F|)$ for $\gamma$, where $d_e$ is 4 for each of PD's two tests and 3 for P2's one; $127/|E|$, $7/|E|$ and $15/|E|$ in place of $63/|E|$, $6/|E|$ and $7/|E|$ in P2; and, in the last round, the best spread of $k'-1$ points over $t$ trees, with $2/2^{256}$ or $1/2^{320}$ in place of $3/|F|$. The tests of A3 exclude at most a fraction $2^{-120}$ of $E$. So Theorem A holds for these sets.

*Proof.* We go through the proofs on [the signature's page](one-call-device-signatures.md). Its Lemma 1 uses only the shape of the quarter-round, which BLAKE2b shares on 64-bit words. Lemmas 2 to 4 use of the fields only that they have characteristic 2 and contain $K$, that the $\nu_j$ are independent over $`\mathbb F_2`$, and that $\iota$ is $K$-linear and injective. These hold, since $E$ has at least as many bits as a slot has constraints and $F$ has a larger degree than $E$. In P2, seven linear equations on 64-bit words fix the output, and eleven fix the rest of the initial state. They pack into five elements of $E$ as two and three, so the polynomial in $\theta$ has degree 7.

For Lemma Z, the rows whose zones have weight zero are the last four of 16, or the last eight of 32. After two or three folds they make the last of four rows, whose zone is uniform over $E$ because the folding weights span $E$. From there the proof of Lemma 5 is the same. It has three equations, in the entries of $G$ that pad the second messages of the last two rounds and the entry at the position of weight 1, and any values may be fixed at the zone's other positions.

It remains to count what the tests on dimension exclude. The degree of $E$ is prime, so a proper subspace $V_b$ grows whenever $u_b\notin K$. That is enough in PD. In P2, $V_1$ has dimension 2, and $V_2$ has dimension 4 unless $u_1$ is a quotient of two elements of $V_1$. There are at most $|K|^3+|K|^2$ such quotients, a fraction below $2^{-127}$ of $E$. Then $u_2\notin K$ gives dimension 5.

The limit $t\le30$ of Section 1 only made room for the challenges. In PD, steps 0 and 9 need 640 and 663 bits, grinding included, of the 704 in a state and its squeeze. In P2 they need 832 and 930 of 1,176. In the other rounds a challenge in $E$ and its grinding bits fit in the state. Lemma Q needs $2^n\varepsilon_0\ge2^{120}$ and prefixes of fewer than $2^{24}$ bits, which hold, and it treats two squeezes as one function. In the proof of Theorem A, every leaf call holds 512 bits of the $W_l$, a node or a call of the cap's chain holds two digests, and a call above $s$ has room for A2. $\square$

[The same script](../../code/signing/preimage-proof-signature/sets.py) tallies the errors, bytes and calls. For signing, it counts the calls of a signer that draws each mask once. At the default set, that signer makes 8,000.

| Our set for | PD | P2 |
|-|-|-|
| Digest bits $n$ | 352 | 392 |
| Bits of $ask$ and of $cn$ | 256 | 320, from 384-bit seeds |
| Field $E$ | $`\mathbb F_{2^{192}}`$ | $`\mathbb F_{2^{320}}`$ |
| Openings $t$, each among 64 columns | 35 | 47 |
| Coefficients $k'$ | 59 | 79 |
| Grinding bits, in the order of Section 1 | 6, 1, 3, 0, 5 | 0, 0, 0, 0, 8 |
| $`N_{\mathrm{pos}}`$ and $h$ | 5,849 and 115 | 13,903 and 187 |
| $\varepsilon$ | $2^{-192}$ | $2^{-259}$ |
| Theorem A, classical and quantum bits | 176.4 and 128.9 | 196.4 and 128.9 |
| Signature | 31 kB | 55 kB |
| Hash calls to verify | 321 | 559 |
| Hash calls to sign, one pass | 7,000 | 16,400 |
| Hypertree: hash calls to verify | 1,155 | 2,135 |
| Hypertree: hash calls to sign, one pass | 274,000 | 320,000 |

The quantum bits for PD are at $D=2^{62}$, and at any depth it has 95.4. At 128.9 quantum bits, one-wayness is assumed against about $2^{130}$ quantum and $2^{115}$ classical units: for BLAKE3's 256-bit key in $2^{64.8}$ rounds at PD, and for the wide key map at any depth at P2. Both constant terms are about $2^{-99}$, which is $\mathrm{fr}$ for 256 bits of $rnd$, and under H0 they fall to about $2^{-110}$ and $2^{-174}$.

The hypertrees are the sets D4u and Q3u of [the device bound](device-authority-quantum.md), whose Theorem 1 gives them 128.8 and 128.9 quantum bits, for either kind of query. With phase queries (Lemma Ph) our two sets have 127.9 and 128.3. With hash inputs as wide as ours, that page's set for PD verifies in 912 calls, and with wider ones its set for P2 verifies in 1,199. The hypertrees' calls to sign include those that derive their secrets, as ours include those for masks. The calls to verify leave out the circuit's field arithmetic. For our signature that grows with the square of the degree of $E$ over $K$, and it may dominate.

Tighter sets exist here too. At PD, three more bits of grinding in each round give $\varepsilon=2^{-195}$ and 131.9 quantum bits, for 8,100 calls to sign. At P2, $t=48$ with $g=7$ in the last round gives $\varepsilon=2^{-264}$ and 130.5 bits, for 568 calls to verify and 16,600 to sign. With phase queries these sets have 130.9 and 130.0 bits.

The widths come from generic attacks: collision search sizes the digests, and search among $2^{30}$ keys sizes the spend key. With 256-bit digests, our bound at PD would give only 87.9 bits. With a 256-bit spend key at P2, the term for Grover's search among the keys would hold it to 110.1, whatever the function $f$. That is why P2 needs a key map with a longer key.

The classical bounds are looser than at P1. The collision attack above costs $2^{180.8}$ against our PD set, with 16 collisions, beside a bound of 176.4 bits. Against our P2 set it costs $2^{285}$. There $E$ is so large that a forger does better to aim at the last challenge, with a false $Y$ that agrees with the true one at as many points as its degree allows. That search takes about $2^{259}$ queries, and the gap down to 196.4 bits is open.

## 6. The signature in the registry design, and where the proof stops

### What the design's devices do

The design's rule A names the signature scheme by an alg, and the hypertree is alg 1. Section 4 treats ours as a second one. That takes rules A1 to A7 and, since the rule asks for typed keys and ours show no type, the typeless step, none of which costs the circuit a hash call. On the device, the test of A3 on $\lambda$ takes ten products in $E$, and the 32-byte mask cells take [110 more hash calls](../../code/signing/preimage-proof-signature/sets.out) each time the masks are drawn, which our firmware does three times in a run. If types are wanted after all, AP248's spare byte can hold them. The design's assumption of unforgeability, also called SIG, then rests on $`\mathrm{IH}_{-1}`$ and on one-wayness at the level of Section 2.

The two ways to fresh masks cover different failures, so a device with our signer takes both. Under H1 it draws 256 bits of $rnd$ after the user's approval. Its signatures are then no longer a function of the seed, the request and the approval, as the specification asks of a device without state, and an interrupted output that is approved again has new bytes. Under H0, $bh$ hashes the whole self-contained firmware, with the parameters that it reads, as in Section A of [the signature's page](one-call-device-signatures.md). That gives H0 barring a collision in the firmware hash, for which neither Theorem A nor Corollary C has a term. The bound for a device that relies on H0 alone must add one, and at PD and P2 such a device must give $bh$ the $n$ bits of a digest. Only H0 protects a device whose generator repeats, only H1 protects one whose digest misses part of the firmware, and no verifier can check either. A fingerprint of the build's output on a test seed, which the hypertree uses, does not give H0, since two builds can agree on that seed and differ elsewhere. If a device has such a fingerprint, it belongs in $bh$, and not in the derivation of $ask$, which A6 keeps the same for every build.

### Faults

A signer that makes one pass can be attacked by faulting it once and replaying the request with the same $rnd$. If the fault changes the challenges, the two proofs open different columns under the same masks, and so reveal our signer's key. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study such faults on Fiat–Shamir signatures, and how far fresh randomness helps. For our original prover, Proposition 4 of [the signature's page](one-call-device-signatures.md) shows that it stops a class of faults in the Merkle trees and openings, against classical attackers.

Rule A8 adds the design's two passes (rule D5). The device draws $rnd$ once, and computes the signature twice from the seed and the reviewed payment. The first pass sends nothing, and keeps a short tag for each chunk of output. The second releases a chunk only if its tag matches. The device withholds $Y$ unless the verifier's final identity holds, and it applies that page's *trace check*, that every recomputation of the trace agrees.

Even so, stopping is itself a signal. Flip one bit of a public weight that a bit of the trace selects, and the output changes exactly when that secret bit is 1. So whether the device stops reveals the bit. In Section F of that page, 256 approved sessions, each with one precisely placed fault in the emulated firmware, give our signer's key. This is an ineffective-fault attack, of the family that [Dobraunig et al.](https://eprint.iacr.org/2018/071) develop. The design's assumption SIG excludes such faults. For this alg we read it with no faults at all, as Corollary C does. A device could lock itself after a few stops, but that is state, which we set out to avoid. Whether computing on random shares of the trace would help is open.

### Against the hypertree

The two signatures have nearly the same bits, so the choice rests on other things. The costs here are from [the signature's page](one-call-device-signatures.md) and [the hypertree's](ladder-hypertree-signatures.md).

| | Preimage-proof signature | Hypertree, main set |
|-|-|-|
| Hash calls to verify | 258 | 640 |
| Hash calls to sign, in each of two passes | about 9,400, with tags and firmware hash | 105,000, or 128,000 with all its fault rules |
| Cycles for both passes, on a Cortex-M4 | 61 million, emulated | 249 to 295 million, emulated |
| Device RAM | 19.5 kB | 8.6 to 8.8 kB |
| Assumption beside the oracle | one-wayness of $f$ for $2^{30}$ keys | none |
| Reduction to properties of the real hash | none | for static corruption |

The device figures are those of the original prover. [The same firmware](../../code/signing/one-call-device-signatures/device), built for [the cell design](../systems/cell-design.md) with rules A1 to A3 and A5 and that design's use of BLAKE3's standard modes, signs the tighter set in 70 million cycles. So our signature verifies in 40% of the hash calls, and signs in about a quarter of the cycles. In return its model treats one compression function as ideal in family 11 and as concrete in family 12, which we cannot derive from an ideal model of BLAKE3's inner cipher.

It also fails more abruptly. One reuse of masks, through a fault or a careless build, gives the key. The same accident makes our hypertree sign a second value with a one-time key, which allows the grafting attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). [Its page](ladder-hypertree-signatures.md) computes that a forger's try then succeeds with mean probability $2^{-69}$, $2^{-47}$ and $2^{-34}$ after one, two and three extra values. The hypertree's bound in Section 5 does not cover faults either.

### Other limits

We do not prove strong unforgeability, and signatures are not unique. A signer can put any values in the trace's unused words, or pass over the first good nonce, and the verifier still accepts. That freedom, with $rnd$, gives malicious firmware a covert channel to the host. Our games see neither timing, which shows the grinding counts, nor power, and they give the attacker only classical access to a device.

Section 4 treats leaves of at most two keys, whose signatures are verified in the payment's own proof. It does not treat a device that holds keys of both schemes, and we leave open whether their terms simply add.
