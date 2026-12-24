# Short public digests against quantum attackers: the clock test

A recursive proof usually recomputes Fiat–Shamir challenges inside a circuit, which takes it [out of the random-oracle model](../../07-recursion.md). There is a way to stay inside. Each transaction publishes a digest $d$ of its proof's first message $m$, and validators compute the challenge $G(d)$ themselves. The circuit that aggregates the proofs checks that $d=h(m)$ for an ordinary hash $h$, and never evaluates the oracle $G$. Another page develops [this kind of aggregation](../recursion/native-challenge-aggregation.md) for classical attackers.

The digest stays on chain, so we would like it short. How short can it be, if soundness is to be proved against a quantum attacker?

We take proofs with a single challenge and a round error, a bound on the chance that one try lets a false claim through, of about $2^{-136}$ or less. The *clock test*, a quantum walk that runs the cheater forward and backward through its history, turns a cheating prover into an attack on $h$. If the prover makes $q$ queries and wins with constant probability, the attack reaches constant advantage in the time of about $\sqrt q$ runs, where rewinding once gives an advantage of about $1/q$ (Theorem 1). If $h$ is as strong as a random function, a digest of 203 bits keeps an attacker with $2^{64}$ steps below even odds, beside a year of honest grinding. That is all it rules out: to hold the attacker's success below $2^{-20}$ takes 237 bits, and an error of $2^{-155}$. With a second or two of the prover's work, 20 of the bits need not be sent. The reduction uses quantum random-access memory, and a trapdoor that lets it recognize a false statement.

## The clock test

Start with a classical cheater. Suppose that once $m$ is fixed, a false statement survives at most a fraction $\epsilon$ of the challenges. Run the cheater until it wins, and then rerun it with a fresh answer at the same digest. If it wins there again much more often than $\epsilon$, it must be changing $m$ to suit the challenge. Two different messages with one digest are a collision of $h$.

A quantum cheater may hold its messages in superposition, and reading one would disturb it. The property that replaces collision resistance is therefore *collapsing*, due to [Unruh](https://eprint.iacr.org/2015/361): someone who holds a superposition of preimages of $d$ cannot tell whether it has been measured. Our reduction must use the cheater to tell.

Take a cheater that makes one query and always wins. The reduction simulates the oracle, and keeps the answer $\rho$ in a register of its own, a *cell*, which starts in the uniform superposition. The cheater reads the cell and finds a message $m(\rho)$ to suit it, so the state becomes $`\sum_{\rho}|\rho\rangle|m(\rho)\rangle`$, with some workspace. Now run the cheater backward, and ask whether the cell is in the uniform superposition.

- If $m$ was left alone, everything is undone, and the answer is yes.
- If $m$ was measured, the cell holds only the challenges that this one message survives. The cheater can read the cell but cannot change its value, so the cell stays in that small set, and the answer is yes with probability at most $\epsilon$.

With $q$ queries in superposition, there is no one moment at which the cheater learned $\rho$. We can still run it backward and ask after every query. We call this *one rewind*, and it guarantees a yes with probability about $1/q$ when $m$ was left alone.

The clock test puts the moment itself in superposition. It adds a register for the time, spreads the cheater's state over its whole history, and runs a quantum walk that steps forward and backward along that history, asking the same question as it goes. As in Grover's search, amplitudes add up instead of probabilities. If the cheater takes $T$ steps and the walk takes $L$, the advantage that we prove grows like $(L/T)^2/q$, and becomes constant when $L$ is about $T\sqrt q$.

*Grinding* is the rule that an answer counts only if it starts with $g$ zero bits. It divides by $2^g$ the fraction of all answers that one message survives, which benefits both tests. The clock benefits again, since in our bound on its advantage grinding replaces $q$ by about $2^{1-g/2}q$. The advantage $1/q$ of one rewind is unchanged.

## How wide the digest must be

Theorem 1 is a reduction for a fixed hash function. To turn it into a width, we suppose that $h$ is as strong as a random function, and find the width at which the reduction would contradict that.

The collapsing game has two stages, and they are not equally dangerous. Before it submits its superposition, a machine may look for any collision of $h$, and with $t_1$ calls it finds one with probability about $t_1^3/2^w$, for $w$ bits of output. Afterward the digest is fixed, and only another preimage of that digest helps. Grover's search finds one in $t_2$ calls with probability about $t_2^2/2^w$. The advantage against a random function, or a sponge of large capacity, is bounded by about the sum of the two (Section F). This suits the clock test, whose first stage is one run of the attacker and whose long walk falls in the second.

The table is for an attacker with $2^{64}$ steps and success probability 1/2, beside a year of honest traffic at 50,000 transactions per second. Provers grind for $g=12$ zero bits, and a step of the reduction is charged as $c=3$ hash calls. Twenty bits of each digest need not be sent: the prover grinds ten of them to zero, and validators find the other ten by search (Section E). Section G has the details, and [a script](../../code/quantum-proofs/clock-test/widths.py) computes the figures.

| Reduction | $t_1$ | $t_2$ | Its advantage | $\epsilon$ needed | Width (bits sent) | Width if only $t_1+t_2$ counts |
|-|-|-|-|-|-|-|
| One rewind | $2^{66}$ | $2^{66}$ | $2^{-66.5}$ | $2^{-121.1}$ | 266 (246) | 269 |
| Short clock, $L=4T$ | $2^{66}$ | $2^{68}$ | $2^{-58.4}$ | $2^{-123.4}$ | 258 (238) | 266 |
| Long clock, $L\approx 2^{30.4}T$ | $2^{66}$ | $2^{96.5}$ | 1/4 | $2^{-123.8}$ | 203 (183) | 293 |

The advantage is given before subtracting a term in $\epsilon$. One rewind pays for its small advantage bit for bit in the width, and the long clock saves 63 bits over it. In whole bytes the three rows send 31, 30 and 23, and the unsent bits save 3 bytes in each.

The last column asks less of the hash. It supposes only that the advantage is at most $2(t_1+t_2)^3/2^w$, a cube of the whole time. Then the long walk is expensive, it is better to stop early, and the clock saves just 3 bits. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the advantage against a random function by $1251t^3/2^w$, which would add about 9 bits to that column.

[A test program](../../code/quantum-proofs/clock-test/grind.c) grinds with SHA-512 on one server core. A proof costs the wallet about 1.3 seconds on average, and the search costs a validator 0.13 ms per transaction. At 50,000 transactions per second, that is about 6.5 cores for every validator. These times assume that the nonce and the digest come last in their inputs, so that the rest is hashed once. The aggregator's circuit hashes $m$ once. If $d$ is a truncated output, that cost depends on the length of $m$ and not on the width.

## Where this stops

The theorem covers soundness for one challenge, with $m$ opened in full, and for aggregates that are not merged, split or updated afterward. To recognize a false statement, the reduction holds the key to an encrypted witness that $m$ must carry. If the real key is a public random string, the theorem reaches only failures that can be recognized efficiently without a trapdoor. Section A says what else an application must assume, and the widths above take its error terms to be zero. One of [our proofs with a single challenge](../short-proofs/single-challenge-proofs.md) puts Theorem 1 to use, and [extraction by filling a table](table-filling-extraction.md) treats several rounds with Merkle openings.

The widths are for ideal functions, so they are heuristic for any named hash. If it is a sponge, our bound for the long clock needs a capacity of about 300 bits, since the whole time counts against the capacity as a cube. For a chain with 256-bit chaining values, our bound supports only the long clock (Section F). The widths also depend on quantum RAM: without it, we estimate 364 bits for the long clock and more than 400 for the others.

At 256 bits the proof's own error becomes a limit. Counting the zero bits, the clocks of the table need a round error $\epsilon 2^{-g}$ of about $2^{-136}$, and one rewind needs $2^{-133}$. Our [profile P1](../../conventions.md#security-bounds) has $2^{-128}$ and 256-bit digests. With these the theorem rules out even odds up to $2^{61.9}$ steps by one rewind, and up to $2^{61.3}$ by the clock. That count includes the honest provers, who run inside the machine that we rewind. For the same reason, a width of 203 bounds the success of even an idle attacker only by $2^{-5.3}$.

## Related work

One rewind is an analogue of the measure-rewind-extract technique of [Ge, Liao and Xue](https://eprint.iacr.org/2024/777), which builds on the measure-rewind-measure technique of [Kuchta et al.](https://eprint.iacr.org/2021/454) The clock comes from [Reichardt](https://arxiv.org/abs/0904.2759)'s and [Cornelissen et al.](https://arxiv.org/abs/2005.01323)'s conversions of quantum algorithms into span programs. [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) treat Fiat–Shamir by measuring and reprogramming a query. Rewinding a quantum prover many times is the subject of [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334), [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543), [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) and [Chiesa et al.](https://eprint.iacr.org/2025/947)

If $G$ took $m$ in full, a statistical hypothesis like (E) would give soundness with no rewinding, by a reduction to quantum search. [Unruh](https://eprint.iacr.org/2017/398) does this for statistically sound protocols, and [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) (Theorem 3.4) under a lossy key, a relative of our key with a trapdoor. Their bound would be $8(q+1)^2\epsilon 2^{-g}$. Theorem 1(c), with $h$ the identity, gives half of that, which at the round error of P1 rules out even odds up to $q=2^{62.5}$. With a 256-bit digest it does so up to $2^{61.9}$. [Dall'Agnol and Spooner](https://eprint.iacr.org/2022/786) give a commit-and-open protocol that is secure against quantum attackers exactly when its hash is collapsing.

[Zhandry](https://eprint.iacr.org/2022/678) and [Cao and Xue](https://eprint.iacr.org/2022/671) derive collapsing from collision resistance for functions that have few preimages or are suitably regular. A public value per item also appears in the aggregate signatures of [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) and of [Aardal et al.](https://eprint.iacr.org/2024/311)

## What Lean checks

The [Lean files](../../lean/quantum-proofs/clock-test) prove the three advantages of Theorem 1, with its constants, for every attacker in the model of Section A (`clock_test`, `long_clock` and `one_rewind`). There the clock test is the walk on the projectors $A$ and $B$ of Section C, written in the frame of time $T_0$, where the flag at time $T$ is the winning predicate. They also cover Lemmas 1, 2, 4 and 5, and Lemma 3 in the form that Lemma 6 uses. As an instance, a constant hash loses to a one-query attacker, with advantage at least 1/2. With 12 bits of grinding it also loses to one rewind, at an $\epsilon$ for which the bound is positive only because of the factor $2^{-g}$ (`rewind_after_grinding`). Under any hash, an attacker that never wins at one point with two messages gives the advantage 0, and so wins with probability at most $4(q+1)^2\,2^{-g}\epsilon$ (`one_message`). Running times and the term for bad keys in Section A are argued only on this page.

## A. Model and games

All spaces are finite-dimensional, and we identify a predicate on basis states with its diagonal projector. A procedure that measures as it goes leaves a *mixture*: a family of unnormalized vectors, one for each classical history. The *weight* of a mixture is the sum of their squared norms, which is the probability of those histories.

### The scheme

**Digest.** Fix a hash $h$ with $w$ bits of output. The digest of a message $m$ is $d=h(m)$. We think of $h$ as a standard hash with a tag of its own, truncated to $w$ bits.

**Challenge.** $G$ is a random oracle that no circuit evaluates, and the attacker may query it in superposition. The challenge is its answer at the *point* $y=(\mathrm{ctx},x,d)$, which is queried in full. An answer is *valid* if its first $g$ bits are zero, so a fraction $\varpi=2^{-g}$ of the answers are valid.

The string ctx is fixed by consensus. It holds the network, the consensus rule set, the identifier of the relation, the digest of the reference string and all parameters, including $g$ and the numbers $g_h,g_s$ of unsent bits (Section E). The string $x$ holds only what the ledger publishes for each transaction in any case, such as its actions (its spends and outputs). The message $m$ holds ctx, the rest of the statement, the first message of the proof and a nonce. The rest of the statement is the wallet's anchor (the ledger state that it proves against), its note commitments and its nullifiers. These are not published per transaction, so the *block proof*, which stands in for all the proofs of a block, must link them to the aggregate.

**A rule for provers.** The prover tries nonces until the answer is valid. For a try to cost one call of $h$, the rest of $m$ must stay fixed, and with it the prover's randomness. That needs care, because two responses on the same randomness can reveal the witness.

So the randomness is a pseudorandom function, under a key derived from the seed, of fresh random bits, ctx, $x$, the statement fields of $m$, the witness, the wallet's build and the attempt number. The nonce is the least accepted one in an order fixed by consensus, even when the search runs in parallel. A change of fee or anchor restarts the search. The whole transcript is then determined by the input of the pseudorandom function, so two runs, even on cloned wallets, either give the same transcript or use different inputs. The rule serves privacy, and the soundness theorem does not use it. This page proves nothing about zero knowledge or about what the digest $d$ hides.

### The soundness game

A pair $\mathsf{k}$ of a reference string and a trapdoor is sampled classically before time 0. Let $`\mathrm{Win}_{\mathsf{k}}(y,m,\rho,z)`$ be an efficiently computable predicate. It says that the proof with first message $m$, challenge $\rho$ and response $z$ is accepted, and that the statement is false, as decided from $(x,m)$ with the trapdoor.

**Hypothesis (E).** For every $(\mathsf{k},y,m)$, let $`\mathrm{Bad}_{\mathsf{k}}(y,m)`$ be the set of valid $\rho$ such that $`\mathrm{Win}_{\mathsf{k}}(y,m,\rho,z)`$ holds for some $z$. This set has density at most $\epsilon$ among the valid answers.

The hypothesis is statistical, since $z$ need only exist. It can fail if $z$ opens a commitment in $m$ that binds only computationally, such as a Merkle root, since each challenge may then have some opening that passes. It also counts strings: the whole challenge is read from the answer, and any bias in turning bits into field elements or indices is part of $\epsilon$. If a short answer were expanded by another hash, (E) would have to hold for that fixed function at every $m$.

The attacker $\mathcal{A}^G$ reads $\mathsf{k}$ and writes $(y,m,z)$ to its output registers. It wins if $G(y)$ is valid, $d=h(m)$, and $`\mathrm{Win}_{\mathsf{k}}(y,m,G(y),z)`$. The probability of winning includes the choice of $\mathsf{k}$. If $h$ has a key, we make it part of $\mathsf{k}$.

**Bad keys.** Often (E) holds only outside a set of bad keys $\mathsf{k}$, of probability $\delta$. If the check of a win can tell whether $\mathsf{k}$ is in that set, let Win be false there. Then (E) holds for every key, and the probability of winning falls by at most $\delta$. Otherwise the right side of each bound in Theorem 1 and Proposition 2 loses $\delta$. The reason is that the reductions use $\mathsf{k}$ only as a control, (E) enters only the measured case or the reruns with the same message, and there the bad keys have weight at most $\delta$. Section G says how large $\delta$ may be.

**Applications.** In an application, $\mathcal{A}$ contains the real attacker, the honest parties, the extractor that recovers $m$ and $z$ from the block proof, and the search for the first false transaction. All of their time counts. The application rests on three further assumptions.

1. The message $m$ carries an encryption of the witness under a key in the reference string. The holder of the trapdoor decrypts it, and Win calls the statement false if the result is not a witness. The attacker chooses the ciphertext, so an average rate of decryption failures does not suffice. Suppose that some witness has a ciphertext whose decryption is not a witness, and that a proof made from this pair can answer more than a fraction $\epsilon$ of the challenges. It wins at each of them, so (E) fails for that key. The error that counts is the probability of such keys, which is part of $\delta$.
2. Without a trusted setup, that key is a public random string, and keys with a trapdoor are pseudorandom. Switching to such a key costs the advantage against this assumption, at time $cT$, which includes the honest work. If the string is expanded from a seed, the reduction must plant the key in that expansion, which takes one more programmable oracle, not evaluated by the block proof. For a seed fixed independently of that oracle, this costs nothing ([Section B](../short-proofs/single-challenge-proofs.md#b-the-lane-scheme) of the page on proofs with one challenge).
3. There is one non-recursive block proof, with a straight-line extractor (one that does not rewind), which fails with some extraction error, taken over all the blocks of the run. Its oracle is independent of $G$ and is simulated in the work registers of $\mathcal{A}$, since the extractor may not touch the cells of $G$. Section G bounds this error for a hash-based block proof.

Under a key with a trapdoor, call a run a *failure* if a block is accepted for which extraction fails, or for which some extracted ciphertext does not decrypt to a witness. This includes every run in which a false statement is accepted. The probability of a failure is at most the probability that $\mathcal{A}$ wins, plus the extraction error, plus $\delta$ if Win was made false on the bad keys.

The switch of keys carries over only events that can be recognized in time $cT$ without the trapdoor. So under the real key the theorem bounds those events of this kind that imply a failure when the key has a trapdoor, and not false statements as such. Whether the note that a payment spends exists, for example, cannot be seen without the trapdoor.

### The attacker as a sequence of unitaries

We *purify* the oracle: each point $y$ has a cell that holds its answer and starts in the uniform state $|+\rangle$. A query is a unitary controlled on the input register and on the value of the cell that it names.

$\mathcal{A}$ is a sequence of unitary steps $`U_0,\ldots,U_{T_0-1}`$ on the space $\mathcal{S}$ of work registers and cells. At most $q$ steps are queries, at fixed times, and the others do not touch the cells. For a program whose query times are not fixed, take $q=T$, the total length defined below. One work register holds $\mathsf{k}$, purified by a copy, and every step uses it only as a control. The time to sample the reference string and trapdoor is charged as idle steps. We write $\phi$ for the final state, $\Pi$ for the winning predicate, and $\Pi_y$ for the predicate of winning at the point $y$.

We append the check of $\Pi_y$ to the attacker. For a classical $y$, the *tail* $`U_{T_0},\ldots,U_{T-1}`$ computes $\Pi_y$ reversibly into a flag on fresh zero ancillas, using $\mathcal{S}$ only as a control. It is padded to one length for all points. Put $\bar{T}=T+1$, and assume throughout that $4000\le q\le T$.

### The cost model

The unit of time is one hash call, and a step of $\mathcal{A}$ is a piece of work worth at most one unit. Machines have quantum random-access memory as large as their running time. They have no advice, so precomputation on $h$ counts in $T$. Gates are exact. All statements are at one size, so the theorem means an explicit reduction: the machine that its proof builds from $\mathcal{A}$ has the stated time and advantage.

A *clock step* applies $U_t$ or $`U_t^{*}`$ for an index $t$ held in superposition, or a reflection on one cell or flag. We charge it $c$ units. It needs random reads of the list of steps, random-access swaps on the workspace of $\mathcal{A}$, and an update of the simulated oracle.

Reductions keep the cells in [Zhandry's](https://eprint.iacr.org/2018/276) compressed form, which stores only those that have left the state $|+\rangle$. They use a history-independent table, as in [Bernstein, Jeffery, Lange and Meurer](https://eprint.iacr.org/2013/199), and a clock step adds at most one entry to it. Once $y$ is measured, its cell is held in a separate register. A step at a known time, with one measurement of the held cell, is also charged $c$, though it needs random access only to the table.

The theorem leaves $c$ as a parameter. Its value is worked out on [the table-filling page](table-filling-extraction.md#the-cost-of-a-clock-step). It is 1 when only calls of $h$ are counted, and 2 to 4 for a RAM program, for which $q=T$. For a list of gates it is around 8 if a memory access is priced the same as a gate. It is around $2^9$ if accesses are charged per address bit.

### What we ask of the hash

**Collapsing** ([Unruh](https://eprint.iacr.org/2015/361), Definition 22). A machine submits a classical value and a register supported on its preimages under $h$. The register is either measured or left alone, and the machine then outputs a bit. We write $`\mathrm{cl}_h(t_1,t_2)`$ for a bound on the difference between the two probabilities of 1, for machines that take strict time $t_1$ up to the submission and $t_2$ after it. For a keyed $h$ the probabilities include the key.

## B. Tools

### Potentials

Our tests easily detect the part of a state that lies on large eigenvalues of some operator $Z\ge 0$, and struggle with the part on small ones. One number measures the difficulty. The *potential* $\langle u\rangle_Z$ is the least $C\in[0,\infty]$ such that $|\langle\psi|u\rangle|^2\le C\langle\psi|Z|\psi\rangle$ for all $\psi$.

For a unit vector, the next lemma shows that this is the mean of $1/\lambda$ over its eigenvalues $\lambda$. If $\lambda$ were a probability of success, it would be the expected number of tries. If $Z$ is the Laplacian of a grounded electrical network and $u$ is a vertex, it is the effective resistance from $u$ to ground.

**Lemma 1 (potentials).** (a) If $u=\sum\alpha_lb_l$ in an orthonormal eigenbasis of $Z$ with eigenvalues $\lambda_l$, then $\langle u\rangle_Z=\sum|\alpha_l|^2/\lambda_l$, with $0/0=0$. (b) For every linear map $K$, $`\langle K^{*}u\rangle_{K^{*}ZK}\le\langle u\rangle_Z`$.

*Proof.* (a) Cauchy–Schwarz gives the upper bound, and it is attained at $\psi=\sum\alpha_lb_l/\lambda_l$. If $\lambda_l=0\ne\alpha_l$, then $\psi=b_l$ shows that the value is infinite. (b) Apply the definition to $K\psi$. ∎

### Walks on two projectors

Two projectors split the space into planes, and alternating the two reflections rotates each plane by its own angle. This is Jordan's lemma, in the form that we need.

**Lemma 2 (planes).** Let $A,B$ be projectors, and let $b_l$ be an orthonormal eigenbasis of $BAB$ on the range of $B$, with eigenvalues $\sin^2\theta_l$ for $\theta_l\in[0,\pi/2]$. The spaces spanned by $b_l$ and $Ab_l$ are orthogonal to each other and invariant under $A$ and $B$. On each, $\mathsf{W}=(1-2A)(2B-1)$ has eigenvalues $e^{\pm 2i\theta_l}$.

*Proof.* $`BAb_l=\sin^2\theta_l\,b_l`$ gives invariance, and $`\langle b_l|A|b_{l'}\rangle=0`$ for $l\ne l'$ gives orthogonality. In a two-dimensional space both factors of $\mathsf{W}$ are reflections, about $b_l$ and about $(1-A)b_l$. These are at angle $\theta_l$, so the product is a rotation by $2\theta_l$. If $\theta_l$ is 0 or $\pi/2$, the space is a line and $\mathsf{W}b_l=\pm b_l$. ∎

We call $\lambda_l=\sin^2\theta_l$ the *overlap* of space $l$. To detect it, we rotate by an amount that a counter controls. The *signed walk* of length $\Lambda$, with a counter $n\in[0,\Lambda]$, applies $\mathsf{W}$ at each step $i\le n$ and $\mathsf{W}^{-1}$ at each later step. A step is one reflection about $A$ between two controlled reflections about $B$. The eigenvectors of $\mathsf{W}$ get the phases $e^{\pm 2i\theta(2n-\Lambda)}$.

Start the counter in the uniform superposition of $L$ values. If the overlap is 0, all the phases agree and the counter stays as it was. If the overlap is small but positive, they drift apart. The next lemma bounds the probability $a_L$ that the counter is found to have changed. For small $\lambda$ it grows like $L^2\lambda$, until it nears 1.

**Lemma 3 (the counter).** Let $L\ge 2$, $\vartheta_L=4(L^2-1)/3$, $\lambda=\sin^2\theta$ and $`a_L(\lambda)=1-|L^{-1}\sum_{n<L}e^{4i\theta n}|^2`$. Then

- (a) $`a_L=2L^{-2}\sum_{n,n'<L}\sin^2(2(n-n')\theta)\le\vartheta_L\lambda`$;
- (b) $1-a_L\le 1/(4L^2\lambda(1-\lambda))$;
- (c) $1/a_L\le 1+1/(\vartheta_L\lambda(1-\lambda))$.

*Proof.* Put $\xi=2\theta$, so that $\sin^2\xi=4\lambda(1-\lambda)$ and $1-a_L=\sin^2(L\xi)/(L^2\sin^2\xi)$. This gives (b). Expanding the square gives the identity in (a), and the inequality follows from $|\sin j\xi|\le|j\sin\xi|$ and $\sum(n-n')^2=L^2(L^2-1)/6$.

Claim (c) is equivalent to $L^2\csc^2(L\xi)\ge\csc^2\xi+(L^2-1)/3$, and by symmetry we may take $`0<\xi\le\pi/2`$. If $\xi\ge\pi/L$, then $\csc^2\xi\le(\pi/2\xi)^2\le L^2/4$, while the left side is at least $L^2$. If $`\xi<\pi/L`$, take the logarithm of $`\sin L\xi=2^{L-1}\prod_{j<L}\sin(\xi+j\pi/L)`$ and differentiate twice, to get $`L^2\csc^2(L\xi)=\sum_{j<L}\csc^2(\xi+j\pi/L)`$. The terms with $j\ge 1$ sum to an even convex function on $(-\pi/L,\pi/L)$. Its minimum is at 0, where $\csc^2x=x^{-2}+1/3+o(1)$ gives the value $(L^2-1)/3$. ∎

### What one query does to a cell

A query can move only a little of a cell's state out of $|+\rangle$ and onto a sparse set of answers. This is why grinding lowers the number of queries in the clock's bound.

**Lemma 4 (one query).** Let $P=|+\rangle\langle+|$ on a cell, let $\Xi$ be the projector on a set of answers of density $I$, and let $O$ be a unitary controlled on the cell. Then for every $\psi$,

```math
\Vert\Xi(1-P)O\psi\Vert^2\le\Vert\Xi(1-P)\psi\Vert^2+\min(1,2\sqrt{I})\Vert\psi\Vert^2.
```

*Proof.* $O$ commutes with $\Xi$. Put $\mathsf{R}=\Xi-(1-P)\Xi(1-P)=\Xi P+P\Xi-IP$. The increase in the squared norm equals $\langle\psi|\mathsf{R}|\psi\rangle-\langle O\psi|\mathsf{R}|O\psi\rangle$, so it is enough to bound the spread of the spectrum of $\mathsf{R}$. Write $`\Xi|+\rangle=I|+\rangle+\sqrt{I-I^2}\,|\chi\rangle`$ with a unit vector $\chi\perp|+\rangle$. On the span of these two vectors $\mathsf{R}$ has trace $I$ and determinant $-(I-I^2)$, and it vanishes on the complement. So its spectrum lies in an interval of length $\sqrt{4I-3I^2}\le 2\sqrt{I}$. The bound 1 is trivial. ∎

## C. The clock operator

We now build an operator $`\mathcal{H}_y`$ that gives an energy to a history of the attacker. It charges for three things: failing to follow the attacker's steps, failing to win at the end, and having the cell of $y$ in the uniform superposition of valid answers at a query or at the output. The history of a winning state pays only the third charge. If $m$ has been measured, that charge is at most proportional to $\epsilon$. If not, we will show that the potential is bounded, so that little of the history lies on very small energies. The signed walk tells the two cases apart.

### Definition

Fix a point $y$. On its cell let $P=|+\rangle\langle+|$, let $V$ project on the valid answers, and let $P'$ project on the uniform state over valid answers. Then $VP=P'VP$, and this operator has norm $\sqrt{\varpi}$.

A time $t\le T_0$ is *marked* if $t=T_0$, or if step $t$ or step $t-1$ is a query. These are the times at which we ask about the cell, and there are at most $2q+1$ of them. The tail has no marks, because a mark after the check had read the cell would resample it under a stale flag. Put

```math
Q=\Big(\sqrt{\min(1,2\sqrt{\varpi})\,\big(q-q^2/(2\bar{T})\big)}+\sqrt{\varpi}\Big)^2,\qquad p=0.499,\qquad p_g=\frac{2p(2q+1)\varpi}{\bar{T}Q},\qquad\kappa=\frac{(2q+1)^2\varpi}{\bar{T}^2Q}.
```

Think of $Q$ as the number of queries after the discount for grinding. The numbers $p$ and $p_g$ will weigh the charges, and $\kappa\epsilon$ will bound the energy in the measured case. Since $Q\ge q\varpi/2$ and $2q+1\le 2\bar{T}$, we have $p_g\le 4/q\le 0.001$.

Add a clock register $t\in[0,T]$, and let $E_t$ project on the vectors $|t\rangle\psi-|t+1\rangle U_t\psi$. Let $\Pi^0$ and $\Pi^1$ be the sums of $E_t$ over even and odd $`t<T`$, and add $|T\rangle\langle T|\otimes[\mathrm{flag}=0]$ to the one that does not contain $`E_{T-1}`$. Let $\Pi^g$ be the sum of $|t\rangle\langle t|\otimes P'$ over the marks. All three are projectors. The *clock operator* is

```math
\mathcal{H}_y=p(\Pi^0+\Pi^1)+p_g\Pi^g\le 0.999.
```

It is easier to read in a frame that moves with the attacker. Let $\mathsf{J}$ be the unitary that, controlled on $t$, moves a state from time $T_0$ to time $t$. It costs at most $T$ clock steps. The *clean space* is the image under $\mathsf{J}$ of the states of the clock and $\mathcal{S}$ with the ancillas zero. This space is invariant: each $E_t$ preserves it by construction, a mark acts at a time when the ancillas are untouched, and at time $T$ the flag equals $`\Pi_y`$.

From now on we conjugate by $\mathsf{J}$. A clean vector is then a list $(\psi_t)$ of vectors in $\mathcal{S}$, and it follows the attacker's steps exactly when the list is constant. Write $`\Delta_t=\psi_{t+1}-\psi_t`$, and write $X^{(t)}$ for the conjugate of an operator $X$ by $`U_{T_0-1}\cdots U_t`$, which is "$`X`$ at time $t$". The three charges are now plain to see:

```math
\langle\psi|\mathcal{H}_y|\psi\rangle=\frac{p}{2}\sum_{t<T}\Vert\Delta_t\Vert^2+p\Vert(1-\Pi_y)\psi_T\Vert^2+p_g\sum_{t\ \mathrm{marked}}\Vert P^{\prime(t)}\psi_t\Vert^2.
```

The history of a final state $u$ is the constant list $Ju$ with entries $u/\sqrt{\bar{T}}$. We write $`\Phi_y(u)=\langle Ju\rangle_{\mathcal{H}_y}`$ for its potential.

### An unmeasured win has bounded potential

Read the energy as that of an electrical network. The times form a path of resistors, and each mark has a wire to ground that carries only vectors in the range of $P^{\prime(t)}$. To bound a resistance, it is enough to exhibit one flow. Ours sends the winning state back along the path and drains it at the marks, each of which takes a share that depends on how heavily the attacker queries $y$ there. The current at time $t$ is essentially the part of the state in which the cell is valid and has left $|+\rangle$, and Lemma 4 bounds that.

**Lemma 5 (clock bound).** If $\Vert\Pi\phi\Vert^2\ge b$, then $\sum_y\Phi_y(\Pi_y\phi)\le\Phi_0\Vert\Pi\phi\Vert^2$, where

```math
\Phi_0=\bar{T}^2\big(\sqrt{5.02\,Q/b}+1.16\big)^2.
```

*Proof.* We first define the flow. Fix $y$. For $`t<T_0`$ let the predicate $X_t$ say that step $t$ is a query on $y$, let $`X_{T_0}`$ say that the output names $y$, and put $`X_{-1}=0`$. All are taken in the conjugated frame. $V$ commutes with every step. Put $`\mathsf{w}_t=V(1-P^{(t)})\phi`$, so that $`\mathsf{w}_0=0`$. The current along the path is $`\mathsf{w}'_t=\mathsf{w}_t+VP^{(t)}X_t\phi`$ for $t\le T_0$, with $`\mathsf{w}'_t=\mathsf{w}'_{T_0}`$ for later $t$ and $`\mathsf{w}'_{-1}=0`$.

Outside $X_t$, step $t$ does not touch the cell, so $P^{(t)}-P^{(t+1)}=(P^{(t)}-P^{(t+1)})X_t$. It follows that $`\mathsf{w}_{t+1}=\mathsf{w}'_t-VP^{(t+1)}X_t\phi`$. So for $t\le T_0$ the current to ground is

```math
\mathsf{g}_t=\mathsf{w}'_t-\mathsf{w}'_{t-1}=VP^{(t)}(X_t-X_{t-1})\phi.
```

It lies in the range of $P^{\prime(t)}$, and it vanishes at unmarked times.

Next we bound the currents. A query preserves its input register, so $X_t$ and $`X_{t-1}`$ are both diagonal at time $t$, and $`(X_t-X_{t-1})^2\le X_t+X_{t-1}`$. Hence $`\sum_{y,t}\Vert\mathsf{g}_t\Vert^2\le(2q+1)\varpi`$. If we split the state along $X_t$, Lemma 4 shows that $`\Vert\mathsf{w}_t\Vert^2`$ grows by at most $\min(1,2\sqrt{\varpi})\Vert X_t\phi\Vert^2$ at step $t$. So $`\sum_y\Vert\mathsf{w}_t\Vert^2\le\min(1,2\sqrt{\varpi})\min(t,q)`$. As $`\sum_{t\le T}\min(t,q)\le\bar{T}q-q^2/2`$, Minkowski's inequality gives $`\sum_{y,\,t\le T}\Vert\mathsf{w}'_t\Vert^2\le\bar{T}Q`$.

Now put $u=\Pi_y\phi$. Since $`\Pi_y=\Pi_yV=\Pi_yX_{T_0}`$ and $`X_{T_0}`$ commutes with $VP$, we have $`u=\Pi_y\mathsf{w}'_T`$. Summation by parts gives, for every list $\psi$,

```math
\langle\psi_T|u\rangle=\sum_{t<T}\langle\Delta_t|\mathsf{w}'_t\rangle+\sum_t\langle P^{\prime(t)}\psi_t|\mathsf{g}_t\rangle-\langle(1-\Pi_y)\psi_T|\mathsf{w}'_T\rangle.
```

The three terms match the three charges. By Cauchy–Schwarz, $`|\langle\psi_T|u\rangle|^2\le C_y\langle\psi|\mathcal{H}_y|\psi\rangle`$ for numbers $C_y$ with

```math
\sum_yC_y\le 2\bar{T}Q/p+(2q+1)\varpi/p_g=2.5\,\bar{T}Q/p.
```

It remains to pass from the last time to the whole history. We have $`\langle\psi|Ju\rangle=\sqrt{\bar{T}}\langle\psi_T|u\rangle-\bar{T}^{-1/2}\sum_{t<T}(t+1)\langle\Delta_t|u\rangle`$, and $`\sum_{j\le T}j^2\le\bar{T}^3/3`$. So $`\Phi_y(u)^{1/2}\le(\bar{T}C_y)^{1/2}+\bar{T}\sqrt{2/(3p)}\,\Vert u\Vert`$. Minkowski's inequality over $y$ finishes the proof. ∎

### The test

To walk on $`\mathcal{H}_y`$ we write it in terms of two projectors. Add a register with four classes, and let $|\mathsf{p}\rangle$ be the state that gives them the weights $p$, $p$, $p_g$ and $1-2p-p_g$. Let $B=|\mathsf{p}\rangle\langle\mathsf{p}|$, and let $A$ apply $\Pi^0$, $\Pi^1$, $\Pi^g$ or 0 according to the class. Then $`BAB=\mathcal{H}_y`$ on the range of $B$. On the times $t$ and $t+1$ we have $`1-2E_t=|t+1\rangle\langle t|\otimes U_t+|t\rangle\langle t+1|\otimes U_t^{*}`$, so a reflection about $A$ is one clock step.

**The test of length $L$.** Given $u$, prepare $Ju$, the state $|\mathsf{p}\rangle$ and a uniform counter. Run the signed walk of length $L-1$. Reject if the counter is still uniform, and accept otherwise.

The test costs at most $T+L$ clock steps, and needs no precomputed list of phases. By Lemma 2, it accepts a vector $u$ in the range of $`\Pi_y`$ with probability $`\langle u|M_y|u\rangle`$, where

```math
M_y=\Pi_yJ^{*}a_L(\mathcal{H}_y)J\Pi_y.
```

Parts (a) and (b) of the next lemma say in two ways that the test tends to accept a state of small potential. Part (c) bounds how often it accepts once $m$ is measured.

**Lemma 6 (the test).** Let $u$ lie in the range of $`\Pi_y`$, and write $\vartheta=\vartheta_L$.

- (a) $`\langle u|1-M_y|u\rangle\le(\Phi_y(u)+1000\Vert u\Vert^2)/(4L^2)`$.
- (b) $`\langle u\rangle_{M_y}\le\Vert u\Vert^2+(\Phi_y(u)+1000\Vert u\Vert^2)/\vartheta`$.
- (c) Under (E), if the register $m$ has a fixed value in $u$, then $`\langle u|M_y|u\rangle\le\vartheta\kappa\epsilon\Vert u\Vert^2`$.

*Proof.* (a), (b) On $(0,0.999]$ we have $1/(\lambda(1-\lambda))\le 1/\lambda+1000$. Combine this with Lemma 3(b) or 3(c), and with Lemma 1(a). For (b), finish by Lemma 1(b) with $`K=J\Pi_y`$.

(c) Let $\Xi$ project the cell on $`\mathrm{Bad}_{\mathsf{k}}(y,m)`$, controlled on the register $\mathsf{k}$. Then $u=\Xi u$, $\Xi$ commutes with every step, and $\Vert P'\Xi\Vert^2\le\epsilon$. Only the marks contribute to $`\langle Ju|\mathcal{H}_y|Ju\rangle`$, which is therefore at most $p_g(2q+1)\epsilon\Vert u\Vert^2/\bar{T}\le\kappa\epsilon\Vert u\Vert^2$. Apply Lemma 3(a). ∎

## D. The theorem

We can now turn an attacker into an attack on collapsing. Part (a) below is the clock test of length $L$. The short clock of our table takes $L=4T$. The long clock takes $L$ of order $\Phi^{1/2}$, and part (b) is one convenient such choice. Part (c) is one rewind.

**Theorem 1 (soundness from collapsing).** Assume (E). Let $\mathcal{A}$ have $T$ steps, the tail included, of which at most $q$ are queries, with $4000\le q\le T$. Suppose that it wins with probability at least $b$. Take $Q$ and $\kappa$ from Section C and $\Phi_0$ from Lemma 5, and put $\Phi=\Phi_0+1000$, $\vartheta_L=4(L^2-1)/3$ and $t_1=c(2T-T_0)$. The following hold in the cost model of Section A.

(a) For all $L\ge 2$,

```math
\mathrm{cl}_h\big(t_1,c(T+L)\big)\ge b\Big(\max\Big(1-\frac{\Phi}{4L^2},\frac{\vartheta_L}{\vartheta_L+\Phi}\Big)-\vartheta_L\kappa\epsilon\Big).
```

(b) If $Q\ge 2^{10}$, then $`\mathrm{cl}_h(t_1,t_2)\ge 0.74\,b-7(2q+1)^2\,2^{-g}\epsilon`$ at $t_2=c\bar{T}(1+2.3\sqrt{Q/b})$.

(c) With no clock, $`\mathrm{cl}_h(t_1,cT)\ge b^2/(q+1)-4(q+1)\,2^{-g}\epsilon b`$.

In each bound the first term comes from the case where $m$ is left alone, and the term in $\epsilon$ from the case where it is measured. In (b), that term is of the order of the probability that Grover's search finds a bad challenge in $q$ queries.

*Proof.* (a) We may assume that the bound is positive. Run $\mathcal{A}$, measure $y$, and measure $\Pi_y$ by running the tail forward and back. This takes $T_0+2(T-T_0)$ steps. If $\Pi_y$ fails, skip the way back, submit a fixed message with its hash, and output 0. Otherwise submit $d$ and the register $m$, which is supported on preimages of $d$. Then run the test, and output 1 if it accepts.

Let $b'\ge b$ be the true probability of winning. Given a win, the submitted mixture of vectors $u$ has weight 1, and by Lemma 5 its total potential is at most $\Phi_0$. Lemma 6(c) bounds the measured case. In the unmeasured case, Lemma 6(a) gives the first term of the maximum. For the second, the definition of the potential at $\psi=u$ gives $`\Vert u\Vert^4\le\langle u\rangle_{M_y}\langle u|M_y|u\rangle`$. By Cauchy–Schwarz over the mixture, $`1\le\sum\langle u\rangle_{M_y}\cdot\sum\langle u|M_y|u\rangle`$. The second sum is the probability of accepting, and the first is at most $1+\Phi/\vartheta_L$ by Lemma 6(b). So the advantage is at least $b'$ times the bracket.

(b) Take $L=\lceil\sqrt{\Phi_0}\rceil$ in (a). Then $`L^2\le 5.2\,\bar{T}^2Q/b`$, and $\Phi/(4L^2)\le 0.26$.

(c) Run $\mathcal{A}$ and submit as in (a). Then measure $P$ on the cell of $y$, undo the steps of $\mathcal{A}$ in reverse order, and measure $P$ again after each query is undone. Output 1 at the first acceptance, and 0 if there is none. This takes $T_0$ steps and one more measurement, so at most $T$ clock steps.

We use the frame and the projectors $X_t$ of Lemma 5. Let $`s_1<\ldots<s_n`$ be the query times, with $n\le q$, and put $`s_{n+1}=T_0`$. For a submitted vector $u$, let $`\mathsf{a}_j`$ be the part accepted at time $s_j$ and $`\mathsf{r}_j`$ the part that remains:

```math
\mathsf{r}_{n+2}=u,\qquad\mathsf{a}_j=P^{(s_j)}\mathsf{r}_{j+1},\qquad\mathsf{r}_j=\mathsf{r}_{j+1}-\mathsf{a}_j.
```

Then $`u=\sum\mathsf{a}_j+\mathsf{r}_1`$, and the weight of output 1 is $`a=\sum\Vert\mathsf{a}_j\Vert^2=\Vert u\Vert^2-\Vert\mathsf{r}_1\Vert^2`$.

In the unmeasured case, $u=\Pi_y\phi$. Only queries touch the cells, so $P^{(s_1)}=P^{(0)}$ and $`P^{(s_j+1)}=P^{(s_{j+1})}`$. The vector $\phi$ lies in the range of $P^{(0)}$, so it is orthogonal to $`\mathsf{r}_1`$.

We claim that $`\mathsf{a}_j=X_{s_j}\mathsf{a}_j`$: a measurement accepts only where the attacker was querying $y$, or naming it. For $j\le n$ we have $`P^{(s_j+1)}\mathsf{r}_{j+1}=0`$, so $`\mathsf{a}_j=(P^{(s_j)}-P^{(s_j+1)})\mathsf{r}_{j+1}`$. This difference of projectors is self-adjoint and vanishes outside $`X_{s_j}`$, which gives the claim. It also holds for $j=n+1$, because $`X_{T_0}`$ fixes $u$ and commutes with $P$. Hence

```math
\Vert u\Vert^2=\langle\phi|u\rangle=\sum_j\langle X_{s_j}\phi|\mathsf{a}_j\rangle.
```

Sum over $y$, and apply Cauchy–Schwarz with $\sum_y\Vert X_t\phi\Vert^2\le 1$. If $b'\ge b$ is the true probability of winning, this gives $b^{\prime 2}\le(q+1)\sum_ya$.

In the measured case, let $u$ be a unit vector with $m$ fixed. The bad set has density at most $\varpi\epsilon$ among all answers, so $\Vert P^{(t)}u\Vert^2\le\varpi\epsilon$, as in Lemma 6(c). Then

```math
a/2\le 1-\Vert\mathsf{r}_1\Vert\le\Big|\sum_j\langle P^{(s_j)}u|\mathsf{a}_j\rangle\Big|\le\sqrt{(q+1)\varpi\epsilon a},
```

so $a\le 4(q+1)\varpi\epsilon$. The advantage is therefore at least $b^{\prime 2}/(q+1)-4(q+1)\varpi\epsilon b'$, which increases with $b'$ wherever it is positive. ∎

## E. Two supplements

### Bits not sent

Grinding can also shorten what is sent. Let the prover require $g_h$ zero bits in $d$ and omit them, as [Baldimtsi, Chalkias, Chatzigiannis and Kelkar](https://eprint.iacr.org/2022/1581) do. Let it omit $`g_s<g`$ further bits too. The validator tries the $2^{g_s}$ completions in order, and takes the first whose answer is valid. An attacker against this format gives one against the full format with $2^{g_s}$ more queries, so the theorem applies.

An earlier completion displaces the honest digest with probability below $2^{g_s-g}$, and the prover then tries again. In all it makes about $2^{g+g_h}$ tries, each of one call of $h$.

### Classical attackers

[Girault and Stern](https://doi.org/10.1007/3-540-48658-5_21) study how long the hash of a first message must be in classical identification schemes, and [Ferradi, Géraud and Naccache](https://eprint.iacr.org/2016/399) shorten it by timing the prover. In our setting the classical reduction is the forking argument of the opening, and it has the same two stages. Let $`\mathrm{cr}_h(t_1,t_2)`$ bound the probability that a classical machine outputs a message at time $t_1$, and a different message with the same hash after a further time $t_2$.

**Proposition 2 (classical attackers).** Assume (E). Let $\mathcal{A}$ be classical, with time $T$ that includes the check of its win, with $q$ queries that include its output point $y$, and with success probability at least $b$. Put $\Phi_c=q\varpi/b$. Then for all $n\ge 1$,

```math
\mathrm{cr}_h(T,nT)\ge b\Big(\frac{n}{n+\Phi_c}-n\epsilon\Big).
```

*Proof.* Run $\mathcal{A}$ and output its message $m$. If it won at $y$, rerun it $n$ times with fresh valid answers at $y$, keeping $\mathsf{k}$, its randomness and all other answers, which are sampled lazily. Output the message of any rerun that wins at $y$ with another message.

Fix $y$ and everything that is kept, and let $\lambda$ be the probability over a valid answer at $y$ that $\mathcal{A}$ wins there. The first run wins at $y$ with probability $\varpi\lambda$. If $\lambda>0$, then $y$ is queried whatever $G(y)$ is. Summing over $y$, the mean of $1/\lambda$ given a win is at most $\varpi q/b$. Some rerun wins at $y$ with probability $1-(1-\lambda)^n\ge n/(n+1/\lambda)$, whose mean is at least $n/(n+\Phi_c)$ by Jensen's inequality. Each rerun wins with the message $m$ with probability at most $\epsilon$. So we succeed with at least the true probability of a win times the bracket, which gives the claim if the bracket is positive. ∎

## F. Ideal hashes

To turn the theorem into widths, we need values for $`\mathrm{cl}_h`$, and we take them from ideal functions. The theorem itself allows an attacker that knows the code of the hash, as it does when a circuit evaluates it. For one that could only call it as a random oracle, the online extraction of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) would apply instead.

Let $h$ be a uniformly random function, truncated to $w\ge 16$ bits, which machines call in superposition. We treat its table as the key of $h$, a part of $\mathsf{k}$ that the collapsing game samples, and that each step touches through at most one call. If (E) holds for every table, Theorem 1 then holds with $b$ and the advantage both averaged over $h$, and its reduction reaches $h$ only through calls. For $t_1$ and $t_2$ calls, Lemma Y(b) of [the page on segments](quantum-ledger-reductions-segments.md) gives the *two-stage bound*

```math
\mathrm{cl}_h(t_1,t_2)\le\beta^2+6\beta u+3u^2,\qquad\beta^2=\frac{\frac{4}{3}(t_1+2)^3+2}{2^w},\qquad u=\frac{1.75(t_2+1)}{2^{w/2}}.
```

This bound is [proved in Lean](../../lean/quantum-proofs/quantum-ledger-reductions/) as `game_gap_bound`. A width at which it is smaller than the right side of Theorem 1 rules out the attacker. The bound counts calls, so strictly it needs only $c=1$, and quantum RAM is free. We read $t_1$ and $t_2$ as time, as one would against a real hash.

For a sponge on a random permutation, Theorem M(b) of [our collapsing bound](sponge-collapsing-bound.md) has the same form, with further terms of order $(t_1+t_2)^3$ over $2$ to the capacity. It needs a cap on the length of $m$, and adds that many blocks to each stage. With a call of the permutation as the unit of time, the widths of the opening table stay the same from a capacity of 275 bits for one rewind, 273 for the short clock and 298 for the long clock. So capacity 512 is ample there. At 256 the bound rules out nothing, since no length of clock gets below 268 at any width.

A chain of compressions, such as SHA-512, can be measured one call at a time from the end, as [Unruh](https://eprint.iacr.org/2016/508) does, if the last block fixes the length of $m$. Take the compression as a random function and a call of it as the unit of time. Then each block before the last adds the two-stage bound at the width of the chaining value, and each stage grows by about the number of blocks. At 256 bits, the width in BLAKE3, a block adds $2^{-56}$ for the long clock, which is negligible beside 1/4, and $2^{-57.4}$ for the other two rows, which is more than their advantage. At 512 bits it adds less than $2^{-311}$.

Classically, $`\mathrm{cr}_h(t_1,t_2)\le(t_1^2/2+t_2)/2^w`$ for machines that hash their outputs: either two calls of the first stage collide, or a new call of the second hits the digest.

## G. Parameters

All widths in this section are in the output of [the script](../../code/quantum-proofs/clock-test/widths.py).

### The setting

The attacker of the opening table has $2^{64}$ steps, and $b=1/2$. We take $g=12$ and $g_h=g_s=10$, so $w-20$ bits are sent.

Allowing for displaced digests, a wallet makes $1.13\cdot 2^{22}$ tries per proof on average. The count is geometric, so one proof in a hundred needs more than 4.6 times the mean. A validator tries about $2^9$ completions per transaction, and $2^{10}$ at worst. In [the test program](../../code/quantum-proofs/clock-test/grind.c) a call takes [0.27 microseconds](../../code/quantum-proofs/clock-test/grind_times.out).

A year at 50,000 transactions per second is $2^{40.5}$ proofs. We charge their grinding, $2^{62.7}$ steps, to $\mathcal{A}$, which brings $T$ to $2^{64.5}$. The times of the queries depend on the data, so we take $q=T$. We allow the tail $2^{40}$ steps, so that $t_1$ is about $cT$. Then $\Phi=2^{190.8}$ and $\kappa=2^{-68.5}$. Other honest work, such as proving and extraction, would add to $T$, and each doubling of $T$ adds 3 bits to the long clock's width and 4 to the others. At $2^{25}$ steps per proof in all, the long clock needs 207 bits.

We accept a width if the bound on $`\mathrm{cl}_h`$ is at most 0.9 times the main term of Theorem 1, and choose $\epsilon$ to use up the rest. The long clock takes $L^2=\Phi/2$. For one rewind and the short clock, the widths ask that $h$ obey the bound even at very small advantage. This is an analogue for collapsing of the optimal collision resistance that [Zhandry](https://eprint.iacr.org/2022/678) considers. The long clock needs the bound only at an advantage near $b/2$.

**The other errors.** At the widths of the opening table, the main term exceeds the bound on $`\mathrm{cl}_h`$ by $2^{-67.6}$ for one rewind, $2^{-59.5}$ for the short clock and $2^{-3.1}$ for the long clock. The table gives all of this to the term in $\epsilon$. Bad keys that the check of a win cannot recognize must share it. Three errors come off $b$ instead: the bad keys that the check recognizes, the advantage of switching keys at time $cT=2^{66.1}$, and the extraction error of the block proof.

For a hash-based block proof with round error $\epsilon'$, the argument of [Lemma C4](../short-proofs/single-challenge-proofs.md#a-block-proof) bounds the extraction error by $6T^{\prime 2}\epsilon'$ for $T'$ queries to its oracle, plus a collision term that is negligible here at 256-bit digests. The count includes the honest parties' queries, so $T'$ is at least $2^{64}$, and we take that value. The bound is then 6 for profile P1, which says nothing. It is 3/8 at $\epsilon'=2^{-132}$, which leaves $b=1/8$, so the long clock needs 206 bits in place of 203, and $\epsilon\le 2^{-125.6}$. At $\epsilon'=2^{-136}$ the widths of the opening table stay as they are, and the long clock needs $\epsilon\le 2^{-124.0}$.

### Other attackers

The next table gives the full width $w$ in other settings, by the two-stage bound with $g=12$.

| Attacker's steps | Honest proofs | $c$ | $b$ | One rewind | Short clock | Long clock | $\epsilon$ for the long clock |
|-|-|-|-|-|-|-|-|
| $2^{60}$ | $2^{35}$ | 3 | 1/2 | 249 | 240 | 190 | $2^{-115.3}$ |
| $2^{64}$ | none | 3 | 1/2 | 264 | 256 | 201 | $2^{-123.7}$ |
| $2^{64}$ | $2^{40.5}$ | 1 | 1/2 | 261 | 253 | 199 | $2^{-123.6}$ |
| $2^{64}$ | $2^{40.5}$ | 3 | 1/2 | 266 | 258 | 203 | $2^{-123.8}$ |
| $2^{64}$ | $2^{40.5}$ | 8 | 1/2 | 270 | 262 | 207 | $2^{-123.6}$ |
| $2^{64}$ | $2^{40.5}$ | 512 | 1/2 | 288 | 280 | 224 | $2^{-123.8}$ |
| $2^{64}$ | $2^{40.5}$ | 3 | $2^{-10}$ | 284 | 276 | 217 | $2^{-133.9}$ |
| $2^{64}$ | $2^{40.5}$ | 3 | $2^{-20}$ | 304 | 296 | 237 | $2^{-142.9}$ |
| $2^{128}$ | $2^{40.5}$ | 3 | 1/2 | 520 | 512 | 393 | $2^{-251.7}$ |

For the long clock, $2^w$ must exceed both $(cT)^3/b$, for the first stage, and $c^2\Phi/b$, which is about $(cT)^2q\,2^{-g/2}/b^2$, for the second. At even odds the two are within a few bits of each other. At smaller $b$ the second takes over, and each halving of $b$ costs 2 bits. If only $t_1+t_2$ counts, the best clock needs 304 bits for $b=2^{-20}$. A sponge needs a capacity of 344 bits for the long clock at that $b$, and 586 in the last row.

**At 256 bits.** For the attacker of the opening table and the best $L$, even odds are ruled out if $\epsilon\le 2^{-122.3}$, and success $2^{-20}$ if $\epsilon\le 2^{-141.3}$. With negligible $\epsilon$ the width alone would bound success by $2^{-30}$.

**The profiles.** Take the round error $\epsilon 2^{-g}$ and the width from [a profile](../../conventions.md#security-bounds), and let $T=q$ include all honest work. The theorem rules out even odds up to $T=2^{61.9}$ for P1 and $2^{124.7}$ for P2, roughly 2 and 3 bits short of their aims of $2^{64}$ and $2^{128}$. The first figure comes from one rewind (the clock reaches $2^{61.3}$), and the second from the clock. A sponge of capacity 512 keeps the first figure and lowers the second to $2^{115.5}$, and capacity 576 keeps both.

**Classical attackers.** Take $T=q$, $b=1/2$ and $n=\Phi_c$ in Proposition 2, with the same shares for the hash and for $\epsilon$. A width of 203 rules out even odds up to $T=2^{100.9}$, and a width of 256 up to $2^{127.4}$, with $\epsilon\le 2^{-120.7}$. To reach $2^{128}$ in this way takes 258 bits. With the round error and the width of profile P1, and the best $n$, the limit is $2^{126}$.

**Without quantum RAM.** Each step of a reduction would have to scan the table of cells. We charge $2^{-10}$ units per entry, a low value that Section F of [the page on filling a table](table-filling-extraction.md) derives. The table starts the second stage with up to $T$ entries and gains at most one per step. We then estimate widths of 422 for one rewind, 413 for the short clock and 364 for the long clock.

[The code folder](../../code/quantum-proofs/clock-test) also checks Lemmas 3, 5 and 6 on small instances.
