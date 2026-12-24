# Tight lower bounds for stateless random-oracle signatures, against forgers that redraw the oracle

Stateless hash-based signatures, such as SPHINCS+, stack one-time signatures in a tall tree. The signer needs nothing but a seed, which suits a [signing device](../../04-signing.md) that may be cloned or rolled back. It pays with slow signing and long signatures. Could a design quite unlike a tree do better?

In a variant of the security game called *salted soundness*, the answer is no for schemes with polynomially many queries, asymptotically and up to constant factors, for each of three costs taken alone: the verifier's queries, the total queries with key generation counted, and the signature's length. The forger has unlimited computation and one extra power: after receiving its last signature, it may *redraw* any answer of the random oracle, or restore an earlier one, at the price of one query. We prove lower bounds for stateless schemes whose only source of hardness is the oracle. Trees of standard shapes withstand this forger, and for keys that must sign exponentially many messages, each bound is met by one of them.

Take such a scheme with $\lambda$ bits of security, a deterministic verifier that accepts every honest signature, and messages of $2\lambda$ bits or more. To support $Q\le 2^{\lambda}$ signatures, it must make $\Omega(\lambda\log Q)$ queries to generate a key, sign once and verify. With polynomially many queries and $2^{\lambda}$ signatures, the shortest possible signature has $\Theta(\lambda^3/\log^2\lambda)$ bits. If the verifier's queries are fixed by its input, it has $\Theta(\lambda^3/\log\lambda)$.

The game asks more than ordinary unforgeability (EUF-CMA), so a scheme that is only EUF-CMA secure may beat these bounds. [A companion page](plain-signature-floors.md) proves weaker bounds for such schemes. At $\lambda=128$, the bounds for many signatures are far below what the trees cost.

## 1. The idea and the main theorem

### Signing with an invented key

Start with a one-time key. The signer has $k$ groups of $b$ secrets, and publishes their hashes. To sign, it hashes the message to choose one secret in each group, and opens those. A forger who has seen one signature knows $k$ true secrets. Let it invent all the others, pretend that they have the published hashes, and run the signing algorithm on new messages. Most of its signatures open an invented secret, which the verifier catches, but one in $b^k$ opens only true ones. Notice that $\log_2b^k$ is the number of bits needed to say which secrets the real signature opened.

In a tree, a one-time key signs the keys of the node below it, which the signer rebuilds from its seed. To reuse such a key, the forger needs other nodes to try, and it gets them by *forgetting*. It winds its invented signer back to a time before the lower node was first built, but keeps the secrets that it has seen opened since. Each try now builds a new lower node from redrawn answers. Sooner or later, one of them calls for exactly the secrets that are known.

The same forger makes sense for any scheme. It collects signatures, invents a secret key and a past for the signer that fit them, and forgets the end of that past. Then it signs again and again, redrawing each oracle answer that the remaining past does not supply. Thanks to the redraws, these answers are true, and each try behaves just like the signer's next signature. The forger wins when a try verifies without reading any invented value that may be wrong.

How many tries does that take? Every forgotten signature passed this very test, because the forger knows the true value of all that their verifiers read. Of course, the test was set with hindsight, but hindsight has a limit. Call an oracle input *hidden* if the signer has read it and no verifier has. If the hidden inputs that $n$ signatures expose can be described in $cn$ bits, there were only $2^{cn}$ tests to choose from, and $n$ signatures in a row are unlikely to pass any of them whose pass rate is much below $2^{-c}$. So about $2^c$ tries suffice, and a secure scheme needs $c$ to be about $\lambda$ or more. The task is now to find short descriptions.

### Exposed inputs get cheaper to name

Number the hidden inputs in the order in which the signer first read them. If key generation and each signature take at most $q$ queries, then after $n$ signatures the numbers run up to about $qn$. Naming those that the next $n$ signatures expose, as a set, takes up to about $\log q$ bits each. But an input's number stays the same while $n$ grows, and low numbers can have short names. Each time that $n$ doubles, the input becomes one bit cheaper, until it is free.

The signer is stateless, so a given signature is as likely to come at one time as at another. We may therefore follow a single signature through all the doublings. Each query of its verifier costs at most about $\log q+(\log q-1)+\dots+1\approx\frac{1}{2}\log^2q$ bits in all.

A key for $Q$ signatures lives through $\log Q$ doublings. If the verifier makes $v$ queries, then in one of these doublings a signature costs at most about $v\log^2q/(2\log Q)$ bits. That must reach $\lambda$, so $v$ is at least about $2\lambda\log Q/\log^2q$. A tree shows why the bound has this form. With nodes of size up to $q$, it needs about $\log Q/\log q$ levels, and each level opens about $\lambda/\log q$ secrets.

### Making invented values true

Redraws can do more. If the forger needs an answer that is not too unlikely, it can redraw until such an answer comes up, and that part of its invention becomes true. We call this *planting*. The values that resist, such as a hash that must equal a long published string, are *pinned*.

Inputs that only one signature uses can be planted, apart from a few pinned ones. At a suitable time, the inputs that signatures share number about $q/\ln Q$ per signature at most, and a few bits describe each. So $q$ must be $\Omega(\lambda\log Q)$.

Planting also brings in the signature's length. Roughly, it takes $\lambda$ bits of information to pin a value, so a signature of $\ell$ bits can pin $\ell/\lambda$ of them. They are spread over the signer's past, which we cut into about $\log Q/\log q$ stretches of geometrically growing length, and the forger works in the stretch that has the fewest. Naming a pinned input takes about $\log q$ bits, so $(\ell/\lambda)\log^2q/\log Q$ must be of order $\lambda$ at least. If the verifier's queries are fixed by its input, restoring answers brings the price of a name down to a constant, and the bound gains a factor of $\log q$.

### The main theorem

A *late* forger redraws and restores only after its last signing query. Section 2 gives the model in full.

**Main theorem.** Take a stateless, perfectly complete scheme with a deterministic verifier, messages of $2\lambda$ bits or more, and $\ell$-bit signatures. Suppose that verification makes at most $v$ queries, key generation at most $q$, and signing together with verification at most $q$, where $\lambda\le q\le\lambda^{O(1)}$. Suppose that every late forger with at most $Q\le 2^{\lambda}$ signatures and $t\ge 1$ queries wins with probability at most $t2^{-\lambda}$. If $\log Q\gg\log\lambda$, then as $\lambda$ grows:

- **(a)** $v\log^2(q/v)\ge(2-o(1))\lambda\log Q$, provided that $q/v\to\infty$.
- **(b)** $q\ge(\frac{\ln 2}{8}-o(1))\lambda\log Q$.
- **(c)** $`\ell\,\log(e+ev\lambda/\ell)\log(qv)\ge(1-o(1))\lambda\log Q\,(\lambda-\frac{1}{2}\log Q)`$.
- **(d)** If the verifier's queries are fixed by its input, $`\ell\,\log(q\ell/\lambda)`$ is also at least the right side of (c).

For one-time signatures, where $Q=1$:

- **(e)** If the verifier's queries are fixed by its input, the public key and signature together take $|pk|+\ell\ge(1-o(1))\lambda^2$ bits.

Part (e) is sharp. At $Q=2^{\lambda}$, each of (a) to (d) is met up to a constant factor by a tree of its own, in (c) and (d) for $q\ge\lambda^3$.

The five parts are Theorem 13, Theorem 12, Corollary 17, Corollary 21 and Theorem 19, in that order, and the trees are in Section 8. Only (d) and (e) need the forger to restore answers. Section 12 says which results are proved in Lean.

Our forger grows out of the one that [Barak and Mahmoody](https://eprint.iacr.org/2008/033) use for one-time signatures, and (b) is this game's form of their conjecture for many-time signatures. [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) use redraws to prove a length of $\Omega(\lambda^2/\log\lambda)$ bits when the verifier's queries are fixed. They show that a conjecture about verifier queries would raise this to $\Omega(\lambda^3/\log^2\lambda)$, and Corollary 7 is this game's form of that conjecture.

### What the bounds cover

The game is strictly stronger than EUF-CMA, as an example in Section 8 shows. Allowing redraws and restores *before* the last signature would ask too much, at least of perfectly complete schemes with a deterministic signer and verifier, enough messages, and query bounds that hold on every oracle. By Theorem A of [the supplement](signature-redraw-floors-anytime.md), such a scheme then withstands only a number of signatures and queries that is polynomial in its own queries, key generation included.

Our forgers are classical, so the lower bounds also apply to schemes that must resist quantum forgers with the same redraws. The security proofs for the trees cover classical forgers, and their parameters do not carry over to a forger that queries in superposition. Grover's search finds a preimage of a $\lambda_0$-bit chain value, root or slot digest with $2^{\lambda_0/2}q^{O(1)}$ queries, so level $\lambda$ needs each of them to have $2\lambda-O(\log q)$ bits. A slot of Proposition 23 then opens about twice as many values, each twice as long, and the lengths grow by a factor of $4-o(1)$. We therefore know (e) to be sharp only against classical forgers.

Three hypotheses of the main theorem can be eased. First, the finite theorems carry the completeness $\alpha$, and (a) to (e) follow from them in the same way if $\alpha=1-o(1)$. This covers a signer that grinds, as in [SPHINCS+C](https://eprint.iacr.org/2022/778), and so either has no bound on its queries or sometimes fails. Cap a run at $q$ queries, and let it overrun with probability at most $\eta$. The cap costs at most $\eta$ of completeness, and a forger of the capped scheme loses at most $Q\eta$ against the true signer. Our forgers win with probability $\Omega(1/\lambda)$, so $Q\eta=o(1/\lambda)$ is enough. If independent trials succeed with probability $\varpi$, a cap of $2\lambda/\varpi$ trials fails with probability at most $e^{-2\lambda}$. The bounds then hold with $q$ as the cap, not the mean.

Second, since our forgers win that often, the bounds stand if the allowed success is $t2^{-\lambda}+o(1/\lambda)$. Third, Theorems 12 and 19 do not use $\lambda\le q$, and (b) implies it.

A signer can escape by keeping state. Section 9 sketches a scheme that beats (a) to (d) at $Q=2^{\lambda}$, with a counter that must never repeat and a cache that grows with use. A counter alone at most halves $\log Q$ in the bounds, and a cache that is rebuilt from the seed counts as key generation. A scheme can also rest on a hard problem outside the oracle, as lattice signatures do, or put a proof about the hash function in place of the verifier. And the bounds leave room for key generation that makes nearly $Q$ queries.

At practical sizes the bounds for many signatures are loose. We [evaluate](../../code/signing/signature-redraw-floors/checks/finite_sizes.py) the finite theorems at $\lambda=128$ and $Q=2^{64}$, under the hypotheses of the main theorem, with the free parameters searched on a grid. A chain tree at this level has $`q<2^{21}`$, $v=2{,}989$ and signatures of 107,424 bits. For $q=2^{21}$, Corollary 9 gives only $v\ge 19$. With $v=2^{12}$ as well, Theorem 16 gives 37 bits, below the 128 that guessing a signature forces. Its ratio $r$ exceeds $2^{34}$, so the forger can afford to plant at the first scale alone. For fixed queries, Theorem 20 gives about 1,600 bits. Theorem 12 gives $q\ge 656$, while shape (ii) of the supplement's Proposition B′ [reads](../../code/signing/signature-redraw-floors/checks/few_signatures.out) 111,827 cells in key generation and one run.

The one-time bound is closer. With $q=2^{11}$, $v=2^7$ and $2^{10}$ queries for key generation, Theorem 19 gives 10,780 bits for key and signature, and a slot with fixed queries takes 19,865.

The counts $q$ and $\ell$ are totals, so they do not bound the share of a device whose signature a host computer completes. That setting, rerandomization and thresholds need other models, such as the one in [the page on unlinkable signing rates](../keys/unlinkable-signing-rates.md).

## 2. Model

**The oracle.** We call the oracle's inputs *cells*. They form a countable set, and all randomness is drawn from countable sets too. The values $f(x)$ are independent, each with its own distribution on a finite set, and $\mu$ is the product distribution. Only queries are counted: time is free, and so are the lengths of keys and answers.

**The scheme.** Key generation $\mathsf{Gen}$ makes at most $q_G$ queries. The signer $\mathsf{Sign}(sk,m)$ may be randomized, and keeps no state. The verifier $\mathsf{Ver}(pk,m,\sigma)$ makes at most $v\ge 1$ queries on every string $\sigma$ of at most $\ell$ bits. Messages lie in a finite set $\mathcal{M}$, and "$`i`$-bit messages" means $|\mathcal{M}|\ge 2^i$. The longest public key has $|pk|$ bits.

Unless we say otherwise, the verifier is deterministic and may choose its queries adaptively. It has *fixed queries* if the cells that it reads are determined by $(pk,m,\sigma)$, so that any randomness enters only its final decision. Chayet et al. call this a deterministic-query verifier (their Definition 3.9).

**The game.** Besides asking for signatures, the forger has three operations, each of which counts as one query.

- $\mathsf{Query}(x)$ returns $f(x)$.
- $\mathsf{Sample}(x)$ *redraws* $f(x)$ from its distribution, and returns the new value.
- $\mathsf{Rewind}(x,y)$ *restores* a value $y$ that $x$ has held.

It wins if $\mathsf{Ver}$, reading the final oracle, accepts its signature on a message that was never signed. This is *salted soundness*, which [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) introduced for succinct arguments, [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) strengthened, and Chayet et al. define for signatures (their Definition 3.18).

We add one restriction. A *late* forger uses neither $\mathsf{Sample}$ nor $\mathsf{Rewind}$ before its last signing query. Such a use would be an *early* redraw, after which the signer reads the oracle as it stands. Our setting is the *late game*, which admits only late forgers. The *plain game* is EUF-CMA, with $\mathsf{Query}$ alone. A scheme has *level $\lambda$ for $Q$ signatures* if every late forger with at most $Q$ signatures and $t\ge 1$ oracle queries wins with probability at most $t2^{-\lambda}$.

**Runs.** A *run* $\rho$ is a uniform message together with the signer's randomness. It executes $\mathsf{Sign}$ and then $\mathsf{Ver}$, in at most $q$ queries, for an integer $q\ge v$. The run *shows* the set $V(\rho)$ of cells that its verifier reads. We put $A(\rho)=1$ if the verifier accepts, and 0 otherwise.

A *world* $\omega$ is an oracle $f$ together with the randomness of $\mathsf{Gen}$. In a given world, runs are independent and identically distributed, and that is all that we use of statelessness. A run reads the cell $x$ with some probability $\phi_x$, and shows it with probability $`\phi'_x`$, where $\sum\phi_x\le q$ and $`\sum\phi'_x\le v`$. The world's completeness is $`\alpha_{\omega}=\mathbb{E}_{\rho}A`$, and the scheme's is $`\alpha=\mathbb{E}\alpha_{\omega}`$. So $`\Pr[\alpha_{\omega}\ge\eta]\ge\alpha-\eta`$.

**Histories.** The *view* $R_i$ of run $i$ is $\rho_i$ and every cell that the run reads, with its value. The view of $\mathsf{Gen}$ is $H_0$, and the *history* after $i$ runs is $H_i=(H_0,R_1,\ldots,R_i)$. Its cells are $`D_i=\mathrm{dom}\,H_i`$. Among them, $S_i=V_1\cup\dots\cup V_i$ have been shown, and the rest are *hidden*. The public part of run $i$ is its *record* $\tau_i$, which is $(m_i,\sigma_i)$ with the cells $V_i$ and their values.

A *fresh run on* a history $H$ answers the cells of $`\mathrm{dom}\,H`$ from $H$, and all other cells by new draws. The forger will need such a run to succeed while its verifier avoids a set $Y$ of cells, which has probability

```math
\beta(H,Y)=\Pr[\text{a fresh run on }H\text{ accepts and }V\cap Y=\emptyset].
```

**Fact 1 (runs are fresh).** Given $H_0$ and the views of any other runs, a run is distributed as a fresh run on them.

*Proof.* Those views form a leaf of a decision tree over independent cells, so they say nothing of the cells that they did not read. And $\rho$ is independent of that leaf. ∎

**Notation.** We write $\log$ for base 2, and $\ln^{+}=\max(\ln,0)$. *Odds* $z$ mean probability $z/(1+z)$. The quantities $\ell$ and $\gamma$ are in bits, while $h$ and $\gamma_1$ are in *nats*, the unit of natural logarithms. Auxiliary parameters, such as $N$, $J$, $\Lambda$, $\theta$ and $d$, are set anew in each section.

## 3. Four tools

Every forger begins by having uniform messages signed and verifying the signatures, which gives it the records $\tau$. With unlimited computation and no further queries, it can then draw a history $H'$ from the distribution of the true history $H$ given $(pk,\tau)$. This is the invented past. The pair $(H',\tau)$ has the same distribution as $(H,\tau)$, so whatever is likely for the true history is just as likely for the invented one. That lets us do all our counting in the true history.

A cell of $H'$ is *real* if the game's oracle has the same value there. The shown cells are real, and the others need not be. The first lemma turns a good probability of avoiding the doubtful cells into a forgery.

**Lemma 2 (tries).** Suppose that after $N$ signing queries the forger holds a history $H'$ with the real $pk$, and a set $Y'$ such that the game's oracle agrees with $H'$ on $`\mathrm{dom}\,H'\setminus Y'`$. If $\beta(H',Y')\ge\varepsilon$ and $|\mathcal{M}|\ge 2N/\varepsilon$, then with $Kq$ queries to $\mathsf{Sample}$ it wins with probability at least $1-e^{-K\varepsilon/2}$.

*Proof.* A *try* executes a new run with the key of $H'$. It answers the cells of $`\mathrm{dom}\,H'`$ from $H'$, and redraws any other cell when this try first reads it. So the tries are independent fresh runs on $H'$. The forger makes up to $K$ of them, and stops at the first that accepts, shows no cell of $Y'$ and has an unsigned message. Each try does so with probability at least $\varepsilon-N/|\mathcal{M}|\ge\varepsilon/2$. Every cell that this try shows is either a real cell of $H'$, which no try has redrawn, or was redrawn in this very try. So the game's verifier reads the same values, and accepts. ∎

The second lemma is the limit on hindsight. A *code* $\Sigma$ is a description that fixes a test $E_i(\Sigma)$ for each run. We put a distribution $\Pi$ on codes in advance, so that $\ln(1/\Pi(\Sigma))$ plays the part of a code's length. Afterwards we may choose any code, or set of codes, whose tests the runs passed.

**Lemma 3 (codes).** Consider consecutive runs $i\in\mathcal{I}$ after a history $H$, and let $H^i$ be $H$ with the views up to run $i$.

- Let $\Pi$ be a distribution on codes $\Sigma$, fixed by $H$. Let $E_i(\Sigma)$ be an event determined by $H^i$, and put $\beta_i(\Sigma)=\Pr[E_i(\Sigma)\mid H^{i-1}]$.
- Let $c_i\ge 0$ depend on $H^{i-1}$ and $`c'_i\ge 0`$ on $H^i$, with $`c_i+\mathbb{E}[c'_i\mid H^{i-1}]\le 1`$.
- Let a set of *good* runs, numbers $`\beta_i^{*}`$ and a set $\mathcal{G}$ of codes depend on everything, in such a way that $E_i(\Sigma)$ holds and $`\beta_i(\Sigma)\le\beta_i^{*}`$ whenever run $i$ is good and $\Sigma\in\mathcal{G}$.

Then

```math
X=\Pi(\mathcal{G})\prod_{i\text{ good}}\frac{c_i}{\beta_i^{*}}\prod_{i\text{ not good}}c'_i
```

has $\mathbb{E}[X\mid H]\le 1$, and so $\mathbb{E}\ln X\le 0$.

*Proof.* Fix $\Sigma$, and picture a gambler who stakes a share $c_i$ of their fortune on $E_i(\Sigma)$ in a fair bet. Run $i$ multiplies the fortune by $`c_i1[E_i(\Sigma)]/\beta_i(\Sigma)+c'_i`$, where the first term is 0 if $\beta_i(\Sigma)=0$. These factors have conditional means at most 1, so their product has mean at most 1. Now average over $\Pi$, and keep only the part on $\mathcal{G}$. That part is at least $X$, since almost surely $E_i(\Sigma)$ implies $\beta_i(\Sigma)>0$ for $\Pi$-almost every $\Sigma$. Jensen's inequality gives the last claim. ∎

If every run is good, we can take $c_i=1$ and $`c'_i=0`$. The lemma then says that, in expectation, $`\sum_i\ln(1/\beta_i^{*})`$ is at most the length $\ln(1/\Pi(\mathcal{G}))$. The weights are there to allow for runs that are not good, such as those that reject. By Fact 1, $\beta_i(\Sigma)$ is a probability for a fresh run on $H^{i-1}$, so $`\beta_i^{*}`$ can be the probability that Lemma 2 needs.

The third lemma is planting. The forger wants to draw views from a conditional distribution $\pi$, while the oracle only offers draws from $\mu$. Rejection sampling bridges the two, except at values that $\pi$ favors by more than a factor $2^{\gamma}$.

**Lemma 4 (planting).** Fix $\gamma>0$. Let $\pi$ be the distribution of some views given information $\mathcal{K}$, and reveal the views in *steps*, in the order of reading, randomness included. A step is *free* if it reads a new cell whose value $\mathcal{K}$ does not list. It is *pinned* if it is free, $\pi(\text{past})>0$, and its value $y$ has $\pi(y\mid\text{past})>2^{\gamma}\mu(y)$.

- (i) For a fixed $\mathcal{K}$ and past, the pinned values have $\mu$-mass below $2^{-\gamma}$.
- (ii) The forger can draw the views from $\pi$, with at most $2^{\gamma}$ expected queries per step, so that the game's oracle holds the drawn value at every free step that is not pinned.

*Proof.* Part (i) is Markov's inequality. In (ii), randomness and listed values need no query. At a free step, let $\varpi$ be the probability under $\pi$ of a pinned value. With probability $\varpi$, draw a pinned value without any query. Otherwise redraw the cell until a value is kept, keeping an unpinned $y$ with probability $2^{-\gamma}\pi(y\mid\text{past})/\mu(y)$. A redraw is kept with probability $(1-\varpi)2^{-\gamma}$, so the step takes at most $2^{\gamma}$ queries on average. Free steps read distinct cells, so none undoes another. ∎

The last lemma assembles a forger. To use it, a theorem supplies a probability $\alpha_0$ that a run is good, and a bound $h$ on the code's length per good run. The forger then needs about $e^h$ tries, or $e^{2h}$ for a success probability that does not shrink with $h$.

**Lemma 5 (assembling the forger).** Suppose that from $N$ signatures and at most $d$ planted steps, the forger obtains pairs $`(H^{\prime\,i-1},Y'_i)`$ as in Lemma 2, whose numbers $`\beta(H^{\prime\,i-1},Y'_i)`$ have the joint distribution of $`(\beta_i^{*})_i`$. For a random $i$, let $\Pr[i\text{ good}]\ge\alpha_0$ and $`\mathbb{E}[\ln(1/\beta_i^{*})\mid i\text{ good}]\le h`$. Let $(p,\varepsilon)$ be either $(\alpha_0/(h+1),e^{-h-1})$ or $(\alpha_0/2,e^{-2h})$, put $K=\lceil 2/\varepsilon\rceil$, and let $|\mathcal{M}|\ge 2N/\varepsilon$. Then with $Nv+4d2^{\gamma}/p+Kq$ queries, the forger wins with probability at least $0.38p$, and at least $0.63p$ if $d=0$.

*Proof.* By Markov's inequality, with probability at least $p$ some $`\beta_i^{*}`$ is at least $\varepsilon$. The forger gives up if planting takes more than $4d2^{\gamma}/p$ queries, which has probability at most $p/4$. It finds the best $i$ without queries, and applies Lemma 2, whose tries succeed with probability at least $1-1/e>0.63$. ∎

## 4. Verifier queries

This section makes the count of Section 1 exact, and needs no planting. The forger asks for $N$ signatures and draws a history $`H'_N`$. For the best $i$, it forgets runs $i,\ldots,N$, while remembering that the cells that they showed are real. That is, it makes its tries on $`H'_{i-1}`$, avoiding $`Y'_i=D'_{i-1}\setminus S_N`$. In the true history, the corresponding probability is

```math
\beta_i^{*}=\beta(H_{i-1},D_{i-1}\setminus S_N).
```

This is Barak and Mahmoody's forger with two changes: it forgets, and redraws take the place of their phase of learning the likely queries.

### The code

Let $U_i=D_i\setminus S_i$ be the hidden cells after run $i$, and $`W_i=V_i\cap U_{i-1}`$ the cells that run $i$ exposes. List the cells that are ever hidden in the order of their first reading, and call the position of $x$ its *rank*, $\mathrm{rk}(x)$. For $x\in U_i$ the rank is at most $q_G+qi$. It is also determined by $H_i$, because a cell is either hidden at the end of the run that first reads it, or never hidden at all.

A code is a set $\Sigma$ of ranks, and the test $E_i(\Sigma)$ says that $A_i=1$ and $\mathrm{rk}(W_i)\subseteq\Sigma$. In a block of consecutive runs, call the accepting runs good, and let $\mathcal{G}$ hold the single code $\bigcup\mathrm{rk}(W_i)$, where the union is over the good runs. This code names only cells of $S_N$, so $`\beta_i(\Sigma)\le\beta_i^{*}`$, as Lemma 3 requires.

The blocks are the doublings. Fix integers $J\ge 1$ and $n_0\ge\max(1,q_G/q)$, and a threshold $\eta\in(0,1]$ for completeness. Put $n_j=n_02^j$, let *block* $j$ be the runs in $(n_j,2n_j]$ for $`0\le j<J`$, and put

```math
N=n_02^J,\qquad\Lambda=J\ln 2,\qquad\theta=\frac{\eta v}{\Lambda},\qquad\Delta=\frac{3q}{\theta}>2.
```

Ranks in block $j$ are at most $3qn_j=\Delta\theta n_j$. To give the low ranks short names, let $\Pi_j$ include each such rank $z$ independently, with odds $\min(1,\theta n_j/z)$. Including the rank $z$ then lengthens a code by $\ln^{+}(z/\theta n_j)$, so a run $\rho$ at position $i$ of block $j$ costs

```math
\mathrm{cost}_i(\rho)=\sum_{x\in V(\rho)\cap U_{i-1}}\ln^{+}\frac{\mathrm{rk}(x)}{\theta n_j}\le v\ln\Delta.
```

Even the empty code has length $\sum_z\ln(1+\min(1,\theta n_j/z))$. Comparing this sum with its integral gives

```math
\ln\frac{1}{\Pi_j(\mathcal{G})}\le\sum_{i\in(n_j,2n_j]}A_i\,\mathrm{cost}_i(\rho_i)+\theta n_j\ln(2\Delta).
```

### One run in all the blocks

Write $`\sum^{*}`$ for $`\sum_jn_j^{-1}\sum_{i\in(n_j,2n_j]}`$, which averages within each block and adds over the blocks. Put

```math
\psi=\ln\frac{12q\Lambda}{\eta v},\qquad h_0=\frac{v\psi^2}{2\Lambda},\qquad\Phi=\frac{\ln^2(\sqrt{2}\Delta)}{2\ln 2}.
```

Here $\Phi$ bounds what one cell costs over all the blocks, and $h_0$ will bound the code's length per run.

To see the first, hold the run $\rho$ fixed. A cell counts in block $j$ only if its rank is at most $\Delta\theta n_j$. So from the first block in which it counts, its costs are at most the positive terms of $`\ln\Delta,\ \ln\Delta-\ln 2,\ \ln\Delta-2\ln 2,\ldots`$. Their sum is piecewise linear in $\ln\Delta$. Each piece is tangent, at its midpoint, to the convex function $z\mapsto(z+\frac{1}{2}\ln 2)^2/(2\ln 2)$, so the sum is at most $\Phi$. Hence, for every world, history and $\rho$,

```math
\textstyle\sum^{*}\mathrm{cost}_i(\rho)\le v\Phi.
```

Sharing this among the $J$ blocks, and adding a term for the empty code, we get

```math
\frac{v\Phi}{J}+\frac{v}{\Lambda}\ln(2\Delta)\le\frac{v(1+\ln(\sqrt{2}\Delta))^2}{2\Lambda}\le h_0,
```

because $`3\sqrt{2}e<12`$.

### A forger that almost always wins

So about $e^{h_0}$ tries should suffice. If the first block is long enough for the costs to concentrate, they do so with high probability.

**Theorem 6 (verifier queries, high success).** Let $\delta\in(0,1]$ and $\Xi=\max(v\psi,h_0+2)$, and suppose also that $`n_0\ge\max\{4\Xi^2/(J\eta)^2,3/(J\eta)\}\ln(1/\delta)`$. Put $\varepsilon=\eta e^{-h_0}/11$ and $K=\lceil 2\ln(1/\delta)/\varepsilon\rceil$, and let $|\mathcal{M}|\ge 2N/\varepsilon$. Then a late forger with $N$ signatures and $Nv+Kq$ queries wins with probability at least $`\Pr[\alpha_{\omega}\ge\eta]-3\delta`$.

*Proof.* We bound the probabilities in terms of the costs, and then bound the costs.

Use Lemma 3 in block $j$, with $c_i=\eta/2$ and $`c'_i=1-\eta/2\ge 2^{-\eta}`$. In place of $`\beta_i^{*}`$ take the smaller number $\beta_i$, which is the value of $\beta_i(\Sigma)$ at the code in $\mathcal{G}$. This makes the block's variable $X_j$ a function of $`H_{2n_j}`$, so we can condition on the blocks one at a time, and Jensen's inequality gives $\mathbb{E}\prod_jX_j^{n_0/n_j}\le 1$. By Markov's inequality, except with probability $\delta$,

```math
\textstyle\sum^{*}A_i\big[\ln\frac{\eta}{2\beta_i}-\mathrm{cost}_i(\rho_i)\big]\le J\eta\ln 2+J\theta\ln(2\Delta)+\ln(1/\delta)/n_0.
```

Let $\Gamma_0=1+\ln 2+(v/\Lambda)\ln(2\Delta)$. By the choice of $n_0$, the right side is at most $J\eta(\Gamma_0-\frac{2}{3})$.

For the costs, let $\Gamma=\Gamma_0+v\Phi/J\le h_0+1+\ln 2$, and fix the world $\omega$. Given the earlier runs, $`A_i(\mathrm{cost}_i(\rho_i)-\Gamma)`$ has mean $`\mathbb{E}_{\rho}[A\,\mathrm{cost}_i(\rho)]-\alpha_{\omega}\Gamma`$. The same $\rho$ can serve for every $i$ in these means, so on every path their $`\sum^{*}`$ is at most $`\alpha_{\omega}(v\Phi-J\Gamma)=-J\alpha_{\omega}\Gamma_0`$. Each term lies in a fixed interval of length $\Xi$, and $`\sum 1/n_j<2/n_0`$. By the Azuma–Hoeffding inequality, except with probability $\exp(-(J\eta/2)^2n_0/\Xi^2)\le\delta$,

```math
\textstyle\sum^{*}A_i(\mathrm{cost}_i(\rho_i)-\Gamma)<-J\alpha_{\omega}\Gamma_0+J\eta/2.
```

If $`\alpha_{\omega}\ge\eta`$, adding the two bounds gives $`\sum^{*}A_i[\ln(\eta/2\beta_i)-\Gamma]<0`$. So some $i$ has $`\beta_i^{*}\ge\beta_i>(\eta/2)e^{-\Gamma}\ge\varepsilon`$. The invented history has such an $i$ with the same probability, and the tries of Lemma 2 then fail with probability at most $\delta$. ∎

More blocks need more signatures, about $e^{\Lambda}$, but fewer tries, about $e^{v\psi^2/2\Lambda}$. The two costs meet at $\Lambda=\psi\sqrt{v/2}$, which puts a square root in the exponent.

**Corollary 7 (the exponent $\sqrt{v/2}$).** Let $q_G\le q$ and $\eta,\delta\in(0,1]$, and let $`\psi_{*}>2`$ solve $`\psi_{*}=\ln(8.5q\psi_{*}/(\eta\sqrt{v}))`$. Put

```math
t=24(v^2+q)\Big(1+\ln\frac{1}{\delta}\Big)\,\eta^{-2}e^{\psi_{*}\sqrt{v/2}},
```

and let $|\mathcal{M}|\ge t^2$. Then a late forger with at most $t$ signatures and $t$ queries wins with probability at least $`\Pr[\alpha_{\omega}\ge\eta]-3\delta`$. For constant $\eta$ and $\delta$, we have $t\le q^{\sqrt{v/2}+O(1)}$. With perfect completeness and $v\le q/2$, a late forger wins with probability at least $1-\delta$ using $O(q^2\binom{q}{\lfloor\sqrt{v}\rfloor}/\delta^2)$ signatures and queries, again given the square of that many messages.

*Proof.* Apply Theorem 6 with $`\Lambda_{*}=\psi_{*}\sqrt{v/2}>1.4`$ and $`J=\lceil\Lambda_{*}/\ln 2\rceil`$. At $`\Lambda=\Lambda_{*}`$ we have $`\psi\le\psi_{*}`$, as $`12/\sqrt{2}<8.5`$. Since $\psi>2$, the ratio $\psi^2/\Lambda$ falls as $\Lambda$ grows, so $`h_0\le\Lambda_{*}`$. Rounding up $J$ leaves $`\psi\le 1.21\psi_{*}`$, so $v\psi/J\le 1.19\sqrt{v}$ and $(h_0+2)/J\le 1.69$. Hence $n_0=\lceil\max(1,11.5v\ln(1/\delta)/\eta^2)\rceil$ is large enough. Then $`N\le 2n_0e^{\Lambda_{*}}`$ and $`K\le 1+22\ln(1/\delta)e^{\Lambda_{*}}/\eta`$, and the theorem needs $`2N/\varepsilon\le 22Ne^{\Lambda_{*}}/\eta\le t^2`$ messages. This gives the first claim. The second follows from $(O(\ln q)/\sqrt{v})^{\sqrt{v}}\le q^{O(1)}$.

For the third, take $\eta=1$, use $\delta/3$ in place of $\delta$, and put $\varsigma=q/\sqrt{v}$. We have $`q^2\binom{q}{\lfloor\sqrt{v}\rfloor}\ge q\sqrt{v}\,\varsigma^{\sqrt{v}}`$, and compare $t$ with this factor by factor. First, $`v^2+q\le q\sqrt{v}\,2^{\sqrt{v}}`$. Second, $1+\ln(3/\delta)\le 2.1/\delta^2$. Third, $`2e^{\psi_{*}/\sqrt{2}}=2(8.5\varsigma\psi_{*})^{1/\sqrt{2}}\le\varsigma`$ once $\varsigma\ge 3.1\cdot 10^6$. For smaller $\varsigma$, both $v\le\varsigma^2/4$ and $q$ are bounded, and the hidden constant absorbs these finitely many cases. ∎

The last bound is that of Chayet et al.'s Conjecture 5.9, when its free function of $v$ is $\lfloor\sqrt{v}\rfloor$. They conjecture it for the plain game, with a further factor $1/\delta'$ and success $1-\delta-\delta'$, and let the forger pick the message length. Section 10 says what is known there. Our match is asymptotic, with a hidden constant of about $e^{122}$ by [a computation on a grid](../../code/signing/signature-redraw-floors/constants.py) (the last line of [its output](../../code/signing/signature-redraw-floors/constants.out)), so at any given size the explicit $t$ is the bound to use. That bound is also large at practical sizes. For $q=2^{21}$ it [exceeds](../../code/signing/signature-redraw-floors/checks/finite_sizes.out) $2^{64}$ by $v=4$, for every $\eta$ and every $\delta\le 1/3$, and $2^{128}$ by $v=31$, at which point 256-bit messages no longer number $t^2$.

For a sense of the gain, fix $v=200$ and let $q$ grow. Barak and Mahmoody's forger, in the plain game, uses one signature and about $q^2\binom{q}{v}$ queries, which is of order $q^{202}$. With the parameters in the proof above, the late forger uses $q^{10+o(1)}$ signatures and $q^{11+o(1)}$ queries, and needs only $2N/\varepsilon=q^{20+o(1)}$ messages. In the other direction, the subset tree of Section 8, with 14 levels that each open 13 secrets, has $v=196$ and withstands $q^{6.5-o(1)}$ signatures and queries.

### A bound at a given security level

To bound a scheme's level, a modest success probability is enough. Expectations can then replace concentration, and the first block can be short.

**Theorem 8 (verifier queries, in expectation).** With $\eta=\alpha>0$ and any $n_0\ge\max(1,q_G/q)$, Lemma 5 applies with $N$ signatures, $d=0$, $\alpha_0=\alpha$ and $h=h_0+\ln(1/\alpha)$.

*Proof.* In Lemma 3 take $`c_i=\alpha_i=\Pr[A_i=1\mid H_{i-1}]`$ and $`c'_i=1-A_i`$. Choose a block $j$ uniformly, and $i$ uniformly in it. In an expectation, the pair $`(H_{i-1},\rho_i)`$ may be replaced by $`(H_{i-1},\rho)`$, with one $\rho$ for all $i$. So

```math
\mathbb{E}[A_i\ln(\alpha_i/\beta_i^{*})]\le\alpha v\Phi/J+\theta\ln(2\Delta)\le\alpha h_0.
```

By concavity, $\mathbb{E}[A_i\ln(1/\alpha_i)]\le\alpha\ln(1/\alpha)$. Add the two, and divide by $\alpha$. ∎

**Corollary 9 (verifier queries at level $\lambda$).** Let a scheme have level $\lambda\ge 4$ for $Q$ signatures, with $|\mathcal{M}|\ge 2^{2\lambda}$. If

```math
J=\Big\lfloor\log\frac{\min(Q,\ 0.3\alpha 2^{\lambda}/(\lambda v))}{\max(1,\lceil q_G/q\rceil)}\Big\rfloor
```

is at least 1, then

```math
v\log^2\frac{8.4qJ}{\alpha v}\ge 2J\Big(\lambda-\log\frac{40\lambda q}{\alpha^2}\Big).
```

*Proof.* Use Theorem 8 with the least $n_0$, and the first choice of $(p,\varepsilon)$ in Lemma 5. If the claim fails, then $`h_0<\lambda\ln 2-\ln(40\lambda q/\alpha^2)`$. It follows that $h+1\le\lambda$ and $`Kq\le 6.5e^hq<0.33\alpha 2^{\lambda}/\lambda`$, while $Nv\le 0.3\alpha 2^{\lambda}/\lambda$. So the forger's $t$ queries have $`t2^{-\lambda}<0.63\alpha/\lambda`$, and yet it wins with probability at least $0.63\alpha/\lambda$. ∎

Expensive key generation helps little. A cache that is fixed by the key, and takes $q_G$ queries to build, removes only about $\log(q_G/q)$ of the doublings.

## 5. Total queries, and a sharper bound for the verifier

The code of Section 4 has to single out a few cells among all the hidden ones, and that costs logarithms. With planting, only the cells that two runs share need a code. The forger makes the others real, apart from a few pinned ones.

Take $n\ge 2$ signed runs. The *core* $C_n$ consists of $D_0$ and the cells that at least two runs read. Let

```math
\mathcal{K}=(H_0,\ C_n\text{ with its values},\ C_n\cap S_n),
```

and let $\pi$ be the distribution of $(R_1,\ldots,R_n)$ given $\mathcal{K}$. The free steps of Lemma 4 are then those that read a new cell outside the core. Let $B_i$ be the pinned cells of run $i$, and $B$ their union. We show that for some $n$, both the core and $B$ are small.

A cell that runs read with probability $\phi_x$ joins the core at around $n=1/\phi_x$, and from then on its cost is shared among ever more runs. So each cell weighs on the ratio $|C_n|/n$ for only a few doublings of $n$.

**Lemma 10 (the core is small).** $`\sum_{n\ge 2}\mathbb{E}|C_n\setminus D_0|/(n(n-1))\le q`$.

*Proof.* Fix the world. A cell outside $D_0$ joins the core at its second reading, which comes in run $i$ with probability $(i-1)\phi_x^2(1-\phi_x)^{i-2}$. It then contributes $`\sum_{n\ge i}1/(n(n-1))=1/(i-1)`$, which has mean $\phi_x$. Finally, $\sum\phi_x\le q$. ∎

Outside the core, a run's values are new draws. They can be pinned only because $\mathcal{K}$ reveals something about the run, and beyond the other runs' views it reveals just the names of a few core cells. A name is worth about $\ln d$ nats, where $d$ bounds the number of cells, and each pinned value uses up $\gamma_1$.

**Lemma 11 (few cells are pinned).** If $d\ge q_G+qn$ and $\gamma_1=\gamma\ln 2-\ln q>0$, then $\mathbb{E}|B_i|\le(3\ln d\cdot\mathbb{E}|C_n|/n+3)/\gamma_1$.

*Proof.* Let $H^{-i}$ be $H_0$ with the views other than $R_i$. Let $T_i$ be the cells of run $i$, outside $D_0$, that exactly one other run reads. Let $`T'_i`$ be the cells of $C_n$ that run $i$ alone shows. Both sets lie in $`\mathrm{dom}\,H^{-i}`$, and $\mathcal{K}$ is a function of $`(H^{-i},T_i,T'_i)`$. They are small on average, since $\sum|T_i|\le 2|C_n|$ and $`\sum|T'_i|\le|C_n|`$.

Now fix $H^{-i}$, and guess the two sets as any pair of subsets of its cells. The guess gives a value of $\mathcal{K}$, and we skip it if that value has probability 0. By Fact 1, the steps of run $i$ that read a new cell outside $`\mathrm{dom}\,H^{-i}`$ are draws from $\mu$, and for the true pair these are its free steps. Which values are pinned depends only on $\mathcal{K}$, the views before $i$ and the run's own past. So by Lemma 4(i), each such step is pinned with probability at most $2^{-\gamma}$, and $2^{\gamma}/q$ raised to the number of pinned ones has mean at most $(1+1/q)^q$.

Add over all pairs, with a weight of $1/d$ for each cell in the pair, and keep only the true one:

```math
\mathbb{E}\big[d^{-|T_i|-|T'_i|}(2^{\gamma}/q)^{|B_i|}\big]\le(1+1/d)^{2d}(1+1/q)^q<e^3.
```

Jensen's inequality gives the claim, since by symmetry $\mathbb{E}|T_i|$ and $`\mathbb{E}|T'_i|`$ do not depend on $i$. ∎

### The forger and its code

The forger draws $`H'_n`$ as before, but keeps only its $\mathcal{K}'$. It then draws all the views anew from $\pi$, messages included, planting them by Lemma 4 in at most $nq$ steps. The result is distributed as $(H_n,\mathcal{K})$. The game's oracle agrees with it outside

```math
Y=(C_n\setminus S_n)\cup B,
```

because the values on $C_n\cap S_n$ were read in the game, and planting touches no cell of the core. So $`\beta_i^{*}=\beta(H_{i-1},Y\cap D_{i-1})`$. In Lemma 2, "unsigned" still refers to the messages that were really signed.

A code is now a random *coloring*, in which red cells are to be avoided and blue cells are allowed. Formally, it holds one uniform number for each cell, which makes the cell blue with odds $\chi(x)$. The odds are fixed when the cell is first read. The test $E_i$ says that $A_i=1$ and all of $`V_i\cap D_{i-1}`$ is blue.

We want the colorings that forbid every doubtful cell and still let the runs pass. So let $`S^{\circ}=\bigcup_i(V_i\cap D_{i-1})`$, which lies in $C_n\cap S_n$ and therefore misses $Y$, and put $`\mathcal{G}=\{Y\text{ red},\ S^{\circ}\text{ blue}\}`$. Call the accepting runs good, and take $`c_i=c'_i=\frac{1}{2}`$. For a uniform $i\le n$, Lemma 3 gives

```math
\mathbb{E}\Big[A_i\ln\frac{1}{\beta_i^{*}}\Big]\le\ln 2+\frac{1}{n}\mathbb{E}\Big[\sum_{S^{\circ}}\ln\frac{1}{\chi}+\sum_{C_n\cup B}\ln(1+\chi)\Big].\qquad(1)
```

It remains to choose $n$ and the odds. Fix integers $N>n_0\ge 1$. We average over $n\in(n_0,N]$ with the weights $1/(n-1)$, whose total is at least $\Lambda=\ln(N/n_0)$. Put $d=q_G+qN$ and $\bar{c}=(q+q_G/n_0)/\Lambda$. By Lemma 10, and since $`\sum_{n>n_0}q_G/(n(n-1))=q_G/n_0`$, the average of $\mathbb{E}|C_n|/n$ is at most $\bar{c}$.

The simplest coloring is fair, and costs one bit for each cell that is in the core or pinned. It gives part (b) of the main theorem.

**Theorem 12 (total queries).** Let $\alpha>0$ and $\gamma_1>0$. For some $n\le N$, Lemma 5 applies with $n$ signatures, $nq$ planted steps, $\alpha_0=\alpha$ and

```math
\alpha h=\Big(1+\bar{c}+\frac{3\bar{c}\ln d+3}{\gamma_1}\Big)\ln 2.
```

Consequently, let a perfectly complete scheme have level $\lambda$ for $Q\le 2^{\lambda}$ signatures, with $q_G\le q$ and $|\mathcal{M}|\ge 2^{2\lambda}$. Then as $Q\to\infty$,

```math
q\ge\Big(\frac{\ln 2}{8}-o(1)\Big)\lambda\log Q,\qquad\text{and}\qquad q\ge(\ln 2-o(1))\lambda\log Q\ \text{ if }\log Q=o(\lambda).
```

*Proof.* Take $\chi=1$ and an $n$ with $\mathbb{E}|C_n|/n\le\bar{c}$, and put Lemma 11 into (1).

For the second claim we may assume $q\le\lambda^2$. Take $n_0=\lceil\ln Q\rceil$, $N=\min(Q,\lfloor 2^{\lambda/2}\rfloor)$ and $2^{\gamma}=2^{\lambda}/(N\lambda^5)$. Unless $h\ge\lambda$, collecting signatures and planting then take a vanishing share of the queries that the level demands of this forger. The tries must take the rest, which forces $h\ge\lambda\ln 2-O(\ln\lambda)$. On the other hand $\ln d/\gamma_1\le 1+o(1)$, so $h\le(2+(4+o(1))\bar{c})\ln 2$, where $\bar{c}=(1+o(1))q/\Lambda$ and $\Lambda\ge(\frac{1}{2}-o(1))\ln Q$. If $\log Q=o(\lambda)$, both the 4 and the $\frac{1}{2}$ become 1. ∎

For a bounded $Q\ge 2$, taking $n_0=1$ and $N=2$ gives $q=\Omega(\lambda)$. In their model, Barak and Mahmoody prove more (their Theorem 1.1): $q_G+q\ge(1-o(1))\lambda$, from one signature in the plain game.

When the verifier makes far fewer queries than the signer, a fair coloring is wasteful, since runs can add many more cells to the core than they can show. Leaning the newer cells towards red recovers the bound of Corollary 9 without the factor $J$ inside its logarithm, which matters when $q$ is polynomial.

**Theorem 13 (verifier queries, with planting).** Let $\alpha>0$, $\gamma_1>0$, $\theta\in(0,1]$ and $\psi_1=\ln(1/\theta)$. For some $n\le N$, the first claim of Theorem 12 holds with

```math
\alpha h=\ln 2+\frac{v\psi_1^2+\theta q(\psi_1+2)^2+2q_G/n_0}{2\Lambda}+\frac{3\theta(1+\psi_1)(1+\bar{c}\ln d)}{\gamma_1}.
```

Consequently, let a perfectly complete scheme have level $\lambda$ for $Q$ signatures, with $|\mathcal{M}|\ge 2^{2\lambda}$, $\log q=o(\lambda)$ and $q/v\to\infty$. Suppose that $\xi=\log(\min(Q,2^{\lambda})/\max(1,q_G/v))\to\infty$, and that either $\log Q\le(1-\Omega(1))\lambda$ or $\log q_G=o(\lambda)$. Then

```math
v\log^2(q/v)\ge(2-o(1))\lambda\xi.
```

*Proof.* Take $\chi=1$ on $D_0$, and $\chi=\min(1,\theta n/i)$ on a cell that run $i$ reads first. When we add (1) over $n$, each cell's term has weight $1/(n(n-1))$. We bound the totals cell by cell in a fixed world, using $\ln(1+\chi)\le\chi$.

- *The cells of $S^{\circ}$.* A cell first read by run $i$ is in $S^{\circ}$ by time $n$ with probability at most $`\phi'_x(n-i)`$. So it adds at most $`\phi'_x\sum_{n>i}\ln^{+}(i/\theta n)/n\le\phi'_x\psi_1^2/2`$.
- *The core.* The cells of $D_0$ add at most $q_G/n_0$. For any other cell, given that its second reading is in run $i'+1$, the first is uniform on $[1,i']$. So $\chi$ has mean at most $z\Upsilon(z)$ at $z=\theta n/i'$, where $\Upsilon(z)$ is $1+\ln(1/z)$ for $z\le 1$ and $1/z$ above. As $\Upsilon$ is decreasing, the sum over $n>i'$ is at most $`(\theta/i')(\Upsilon(\theta)+\int_{\theta}^{\infty}\Upsilon(z)dz/z)=(\theta/i')(\psi_1+2)^2/2`$. As in Lemma 10, $1/i'$ has mean $\phi_x$.

For the pinned cells, use Lemma 11 and $\sum_i\min(1,\theta n/i)\le n\theta(1+\psi_1)$. Dividing by the total weight gives the first claim.

For the second, put $\theta=v/(q\ln(eq/v))$, $n_0=\lceil\max(1,q_G/v)\rceil$ and $\gamma_1=\max(1,\ln d/\ln(eq/v))$. Then $h=O(1)+(1+o(1))v\ln^2(q/v)/(2\Lambda)$. Since $d\le 2qN$, planting takes $N^{1+o(1)}(q\lambda)^{O(1)}$ queries. So we can afford $\log N=\min(\log Q,(1-o(1))\lambda)$, and the level forces $h\ge(1-o(1))\lambda\ln 2$. Either of the last two hypotheses gives $\Lambda=(1-o(1))\xi\ln 2$. ∎

## 6. Signature length

A short signature cannot pin many cells, even if its verifier reads many. This section turns that into part (c) of the main theorem.

It helps to picture a tree. After enough signatures, the forger has seen the top levels so often that they are cheap to describe. The bottom levels are so wide that each signature has its own nodes, and a try builds new ones from redraws. In between lies a narrow band, which the forger plants. Only the part of a signature that concerns this band can pin values there, and some band gets no more than its share of the $\ell$ bits.

A general scheme has no levels, so we sort its cells by how soon they would be read. Imagine that key generation is followed by many *unasked* runs, which the forger never sees. They change nothing, since the signer is stateless. Cells that runs often read turn up early among them, and rarer cells turn up later.

In this section and the next, $H_g$ is the history of $\mathsf{Gen}$ and $g$ unasked runs. The records $\tau=(\tau_1,\ldots,\tau_n)$ come from $n$ further runs, which are signed for the forger. Let $S$ be the set of cells in $\tau$, and $P$ the true distribution of all this. A rejecting run gets the signature $\bot$ and the record $(m,\bot)$, and the forger ignores what its verifier read.

### Virtual signers

We need to measure how much the signatures say about the unasked runs. A record can hold far more than $\ell$ bits of information, since a verifier that walks along a hash chain turns one value into many. But those values are real, and do the forger no harm. So we use a measure in which whatever the verifier reads comes free.

A *virtual signer* knows $H_g$ and the messages. It runs the verifier on every list $\vec{\sigma}$ of $n$ candidate signatures, each of them $\bot$ or a string of at most $\ell$ bits, and obtains the records $\tau(\vec{\sigma},f)$. It then picks a list with probability

```math
\nu_u(\vec{\sigma})=u(H_g,\tau(\vec{\sigma},f))/Z_u.
```

Here $u\ge 0$ is any weight that is positive on the support of $P$, and $Z_u$ sums the numerator over all $\vec{\sigma}$. Let $P_u$ be $P$ with the signatures drawn from $\nu_u$ instead, and put

```math
\Psi(n,g)=\inf_u\mathbb{E}_P\ln(1/\nu_u)\ge 0.
```

This is the least length, in nats, that describes $n$ true signatures to someone who knows $g$ other runs and judges each string by what the verifier reads on it. The next lemma says that $\Psi$ behaves like a conditional entropy. We write $\mathrm{KL}$ for the Kullback–Leibler divergence.

**Lemma 14 (virtual signers).** Let $\ell'=(\alpha(\ell+1)+1)\ln 2$, in nats.

- (a) $\Psi(1,g)\le\Psi(1,0)\le\ell'$.
- (b) $\Psi(rn,g)\le r\Psi(n,g)$ for integers $r\ge 1$.
- (c) For $g'\le g$, let $`G=H_{g'}`$, $F=H_g$ and $u=u(G,\tau)$. Then $`\mathrm{KL}(P(F,\tau)\,\Vert\,P_u(F,\tau))\le\mathbb{E}\ln(1/\nu_u)-\Psi(n,g)`$.

*Proof.* For (a), give weight $\frac{1}{2}$ to $\bot$ and $2^{-\ell-2}$ to each string, so that $Z_u\le 1$. A weight may ignore the unasked runs. For (b), take the product of $r$ copies of a weight, for which $Z$ is a product too.

For (c), a virtual signer that knows $F$ can correct the weight to $`u'=u\,P(\tau\mid F)/P_u(\tau\mid F)`$, with $u'=0$ where $P_u=0$. Then

```math
\ln\frac{1}{\nu_{u'}}=\ln\frac{1}{\nu_u}-\ln\frac{P(\tau\mid F)}{P_u(\tau\mid F)}+\ln\frac{Z_{u'}}{Z_u}.
```

The left side has mean at least $\Psi(n,g)$. The subtracted term has mean $\mathrm{KL}$, because $F$ has the same distribution under $P$ and $P_u$. The last term has mean at most 0, because $`\mathbb{E}[Z_{u'}/Z_u\mid F]=\mathbb{E}_{P_u}[P/P_u\mid F]\le 1`$. ∎

### Scales and windows

Fix integers $g_0\ge\max(1,q_G/q)$, $J\ge 1$ and $r\ge 2$, and put $g_j=g_0r^j$ and $n_j=2qg_j$. At *scale* $`j<J`$, the forger asks for $n=n_j$ signatures, and we write $`G=H_{g_j}`$ and $`F=H_{g_{j+1}}`$. The cells of $G$ play the part of the tree's top, and there are at most $n$ of them. The band is the *window* $`\mathrm{dom}\,F\setminus\mathrm{dom}\,G`$, which is read in at most $d=nr/2$ steps.

What one signature says about window $j$ is measured by the drop

```math
\zeta_j=\frac{\Psi(n_j,g_j)-\Psi(n_j,g_{j+1})}{n_j}.
```

By (c) the drops are nonnegative, and by (b) their sum telescopes to at most $\Psi(1,0)\le\ell'$. The verifier's queries are shared out too. Since windows are disjoint, the numbers $v_j=\mathbb{E}[A\cdot|V\cap\text{window }j|]$ add up to at most $\alpha v$.

The forger will plant $F$ from $\pi$, its distribution given $\mathcal{K}=(G,\tau)$. Let $B$ be the pinned cells, which lie in the window and outside $S$. Each of them uses up about $\gamma$ bits of the drop.

**Lemma 15 (few window cells are pinned).** Let $\gamma_2=\gamma\ln 2-\ln(vr)$, in nats. If $\gamma_2>0$, then $`\mathbb{E}|B|\le n\bar{B}_j`$, where $`\bar{B}_j=(\zeta_j+2)/\gamma_2`$.

*Proof.* A virtual signer cannot bias a cell that it never reads, so we hide some cells from it at random. Color each cell red with probability $1/(2v)$, and otherwise blue, independently of all else. Fix $u=u(G,\tau)$. For a given coloring, let $`P_{\mathrm{col}}`$ draw $\vec{\sigma}$ with weight $u$ among the lists whose records have only blue cells, or draw nothing if these have no weight.

A verifier can be stopped at its first red cell, so this draw depends on $f$ only through blue cells. Under $`P_{\mathrm{col}}`$, given $G$, $\tau$ and the blue values, each red window cell is therefore a draw from $\mu$. With "pinned" still defined by $\pi$, Lemma 4(i) shows that $2^{\gamma+1}/r$ raised to the number of pinned red cells has mean at most $(1+2/r)^d\le e^n$.

Now keep only the event $`\mathcal{E}=\{B\text{ red},\ S\text{ blue}\}`$, whose probability over colorings is $(2v)^{-|B|}(1-1/(2v))^{|S|}$. On $\mathcal{E}$ we have $`P_u\le P_{\mathrm{col}}`$, because the blue lists weigh at most $Z_u$ in all. Hence

```math
\mathbb{E}_P\Big[\frac{P_u}{P}(F,\tau)\Big(\frac{2^{\gamma}}{vr}\Big)^{|B|}\Big(1-\frac{1}{2v}\Big)^{|S|}\Big]\le e^n.
```

Since $|S|\le nv$, Jensen's inequality gives $\gamma_2\mathbb{E}|B|\le\mathrm{KL}+2n$. Apply Lemma 14(c), and let $u$ approach the infimum. ∎

### The forger

The top costs at most one bit per signature, and cells beyond the window are so rare that a run seldom shows one that another run has read. The main cost is in the window, where a try must avoid a few pinned cells while its verifier reads many others. So the coloring makes red rare there.

**Theorem 16 (length).** Let $`0<\delta<\alpha`$ and $r=\lceil 2qv/\delta\rceil$. For every scale $`j<J`$, every $\gamma$ with $\gamma_2>0$ and every $\vartheta>0$, Lemma 5 applies with $n_j$ signatures, $d=n_jr/2$, $\alpha_0=\alpha-\delta$ and

```math
(\alpha-\delta)h=\bar{B}_j\ln(1+1/\vartheta)+\vartheta v_j+2\ln 2.
```

With $s=(\ell'+2J)/\gamma_2$ and $\vartheta=s/(\alpha v)$, some $j$ has $(\alpha-\delta)h\le(s/J)\ln(e+e\alpha v/s)+2\ln 2$.

*Proof.* Let $H^i$ be $F$ with the views of signed runs $1,\ldots,i$, and put

```math
D_i^{+}=\mathrm{dom}\,H^{i-1}\setminus\mathrm{dom}\,F,\qquad Y_i=(\mathrm{dom}\,G\setminus S)\cup B\cup D_i^{+},\qquad\beta_i^{*}=\beta(H^{i-1},Y_i).
```

The forger draws $G'$ without queries, plants $F'$, and then draws the signed views without queries. So the game's oracle agrees with $`H^{\prime\,i-1}`$ outside $`Y'_i`$.

Call run $i$ good if it accepts and $V_i$ misses $D_i^{+}$. In a fixed world, $`\Pr[x\in D_i^{+}]\le n\phi_x(1-\phi_x)^{g_{j+1}}\le n/g_{j+1}=2q/r`$. So a run is good with probability at least $\alpha-\delta$.

A code colors $`\mathrm{dom}\,G`$ fairly, makes each window cell red with odds $\vartheta$, and makes all other cells blue. The test $E_i$ says that run $i$ is good and $V_i$ is blue. The set $`\mathcal{G}=\{B\text{ and }\mathrm{dom}\,G\setminus S\text{ red},\ S\text{ blue}\}`$ has

```math
\Pi(\mathcal{G})\ge 2^{-n}(1+1/\vartheta)^{-|B|}(1+\vartheta)^{-|S\cap\text{window}|}.
```

Lemma 3 with $`c_i=c'_i=\frac{1}{2}`$, and Lemma 15, give the first claim. For the second, average over $j$, using $`\sum\bar{B}_j\le s`$. ∎

**Corollary 17 (length at a given security level).** Let the verifier be deterministic.

(i) If $q,q_G\le\lambda^{O(1)}$, $\alpha\ge\frac{1}{2}$, $|\mathcal{M}|\ge 2^{\lambda}$ and $\ell=o(\lambda^3/\log^2\lambda)$, then a late forger with $2^{o(\lambda)}$ signatures and queries wins with probability at least $0.04$.

(ii) Let a perfectly complete scheme have level $\lambda$ for $Q$ signatures, with $|\mathcal{M}|\ge 2^{2\lambda}$, $\lambda\le q$ and $q_G\ge 1$. Take $\xi\le\log Q$ such that $\xi-\log q_G$ and $\lambda-\xi$ are both $\gg\log q$. Then

```math
\ell\,\log(e+ev\lambda/\ell)\log(qv)\ge(1-o(1))\,\lambda\,(\xi-\log q_G)\Big(\lambda-\frac{\xi+\log q_G}{2}\Big).
```

At $Q=2^{\lambda}$ and $\log(qq_G)=o(\lambda)$, this gives $\ell\ge(\frac{1}{4}-o(1))\lambda^3/\log^2q$.

*Proof.* For (i), take $\delta=\frac{1}{4}$, $\gamma=(\ell\log^2\lambda)^{1/3}+2\log(vr)$, $J=\lceil\gamma/\log r\rceil$ and $p=\alpha_0/2$. Then $\gamma$, $\log n_j$ and $h$ are all $o(\lambda)$.

For (ii), take $\delta=1/\log\lambda$, $\vartheta=\ell/(\lambda v)$, and the largest $J$ with $`n_{J-1}\le 2^{\xi}`$. A later scale has more cells to plant, so at scale $j$ the forger can afford only $\gamma=\lambda-\log n_j-O(\log q)$. This is the source of the bound's last factor. The level forces $h\ge\lambda\ln 2-O(\log q)$ at every scale. Multiplying by $\gamma_2\le\lambda\ln 2$ and adding over $j$, we get

```math
(1-o(1))\,\lambda\ln 2\sum_j\gamma_2\le(\ell'+2J)\ln(e+ev\lambda/\ell).
```

This inequality itself gives $J=o(\ell')$. Finally, the $\log n_j$ run evenly from $\log q_G+O(\log q)$ to $\xi-O(\log q)$, in steps of $(1+o(1))\log(qv)$. ∎

## 7. Signature length with fixed queries

Theorem 16 pays a logarithm for each pinned cell, because a try must keep all of its verifier's many cells off the few pinned ones. With fixed queries, changing one answer does not change which cells are read, so the forger can repair answers after making its signature.

Suppose, for example, that the verifier checks that the XOR of $v$ values of $\lambda$ bits equals a given string, with $v$ well above $\lambda$. The forger draws two values for each cell, finds a passing combination among the $2^v$, and restores it. A check that a single cell equals the string is just as unlikely to pass by luck, but cannot be repaired so cheaply. In general, each way of passing a check has a set $I$ of cells that resist repair, and the ways with a large $I$ are very unlikely. We prove this as a variant of Haitner, Nukrai and Yogev's hitting lemma.

**Lemma 18 (hitting).** Let $\mathcal{A}$ be a set of value vectors on at most $v$ cells, each vector of positive mass, and let $\gamma_0>0$ be a number of bits. Then $\mathcal{A}$ splits into *pieces*, each constant on its own set $I$ of cells, with two properties.

- (a) For each integer $i\ge 0$, the pieces with $|I|\ge i$ have total mass at most $2^{-\gamma_0i}$. So $`\mathbb{E}_{\mu}[1_{\mathcal{A}}2^{(\gamma_0-1)|I|}]\le 2`$.
- (b) Fix a piece, and draw $M$ values for each cell outside $I$. With probability at least $1-v2^{\gamma_0}/M$, some choice of one drawn value per cell completes a vector of the piece.

*Proof.* Let $\mathcal{R}$ be what is left of $\mathcal{A}$. Call $I\ne\emptyset$ *heavy* if $\mu(y_I\mid\mathcal{R})>2^{\gamma_0|I|}\mu(y_I)$ for some values $y_I$. Take a maximal heavy $I$, or the empty set if none is heavy. Cut off the vectors of $\mathcal{R}$ with these values as a piece, and repeat. A heavy $I$ has $`2^{\gamma_0|I|}<1/\mu(\mathcal{R})`$, and all pieces with $|I|\ge i$ lie in the $\mathcal{R}$ of the first of them. This proves (a).

For (b), consider the piece's density with respect to $\mu$, outside $I$. By maximality, its marginal on any set $I'$ of cells is at most $2^{\gamma_0|I'|}$. Average the density over all choices of drawn values. This average has mean 1. If two choices use the same draws exactly on $I'$, the product of their densities has mean at most $2^{\gamma_0|I'|}$, so the second moment is at most $(1+2^{\gamma_0}/M)^v$. By the Cauchy–Schwarz inequality, the average is positive with probability at least $\exp(-v2^{\gamma_0}/M)$. ∎

**Accepting answers.** In this section the verifier's final decision may be randomized. Fix $\alpha_V\in(0,1]$, and call answers *accepting* if it accepts them with probability at least $\alpha_V$, as in Algorithm 6.1 of Chayet et al. Now $A$ marks the runs with accepting answers, and $\alpha'=\Pr[A=1]\ge\alpha-\alpha_V$. For a deterministic verifier, $\alpha_V=1$ and $\alpha'=\alpha$. The same convention extends Theorem 16 to randomized decisions, with $\alpha'$ for $\alpha$ and the forger's success multiplied by $\alpha_V$.

**The repair.** Let $\mathcal{A}$ be the accepting answers, given the values on some part of $V$, and split it by Lemma 18. An accepting run's answers lie in one piece, and we write $I$ for that piece's set. Let $\tilde{V}$ be the given part of $V$ together with $I$. We define $\beta$ with $\tilde{V}$ in place of $V$, so a try needs real values only on $\tilde{V}$. After such a try, the forger redraws each cell of $V\setminus\tilde{V}$, real or not, $M$ times, and restores a choice that lies in the piece, as in Algorithm 4.12 of Chayet et al. This takes $v(M+1)$ queries, and multiplies its success by at least $\alpha_V(1-v2^{\gamma_0}/M)$.

### One signature

A signer has only so many keys and signatures to choose from, so it cannot often reach a very unlikely piece. The same bits must pay for the cells of $I$ and for the pinned cells, at about $\lambda$ bits each. If these cells number $s$ in all, a fair coloring separates them with probability $2^{-s}$. Security then needs $s$ to be about $\lambda$ or more, which takes $\lambda^2$ bits.

**Theorem 19 (one signature).** Let the verifier have fixed queries, and let $\ell^{+}=|pk|+\ell$, in bits. For $q_G\ge 2$, $\gamma>\log q_G$ and $\delta\in(0,1]$, put

```math
s=\frac{\ell^{+}+5+\log(1/\delta)}{\gamma-\log q_G},\qquad K=\Big\lceil\frac{2^{s+1}\ln(1/\delta)}{\delta}\Big\rceil,
```

and let $|\mathcal{M}|\ge 2^{s+1}/\delta$. Then a late forger with one signature and $v+q_G2^{\gamma}/\delta+Kq+v(v2^{\gamma}/\delta+2)$ queries wins with probability at least $\alpha_V(\alpha'-5\delta)$. So if $\log(qq_G)=o(\lambda)$, a scheme with level $\lambda$, constant completeness and $\lambda$-bit messages has $\ell^{+}\ge(\lambda-O(\log(qq_G)))^2$.

*Proof.* For fixed $(pk,m,\sigma)$, apply Lemma 18 with $\gamma_0=\gamma$ to all the verifier's cells. Then $\tilde{V}=I$ is a function of $(pk,\tau_1)$. Let $\pi$ be the distribution of $H_0$ given $(pk,\tau_1)$, and $B$ its pinned cells. Let $\mu'$ be the distribution of the view of $\mathsf{Gen}$ on an oracle with the values of $\tau_1$ fixed. Then

```math
P(H_0,\tau_1)\le\mu(\text{values in }\tau_1)\,\mu'(H_0)/|\mathcal{M}|.
```

Put $z=2^{\gamma}/q_G\le 2^{\gamma-1}$. By Lemma 4(i), $`\mathbb{E}_{\mu'}z^{|B|}\le(1+1/q_G)^{q_G}<e`$. With Lemma 18(a), and since there are fewer than $2^{\ell^{+}+2}$ pairs $(pk,\sigma)$, we get $`\mathbb{E}[Az^{|I|+|B|}]<2^{\ell^{+}+5}`$. So $`\Pr[A=1,\ |I|+|B|>s]<\delta`$.

Now apply Lemma 3 to the one run after $H_0$, with a fair coloring, $`E_1=\{A=1,\ I\text{ blue}\}`$, $`\mathcal{G}=\{B\text{ red},\ I\text{ blue}\}`$, $c_1=1$ and $`c'_1=0`$. It gives $\mathbb{E}[A2^{-|I|-|B|}/\beta(H_0,B)]\le 1$, so $\beta(H_0,B)\ge\delta 2^{-s}$ with probability at least $\alpha'-2\delta$. Planting $`H'_0`$, the tries and the repair each fail with probability at most $\delta$. For the last claim, take $\gamma=\lambda-O(\log(qq_G))$. ∎

The proof also works for an adaptive, deterministic verifier, with $V$ for $I$, the bound $|B|\le s$, and red at odds $s/v$. It then gives $\beta\ge\delta(e+ev/s)^{-s}$, and the last claim becomes $\ell^{+}\log(e+ev\lambda/\ell^{+})\ge(1-o(1))\lambda^2$.

### Many signatures

With the scales of Section 6, this budget is spread over $J$ windows, and the public key drops out of it.

**Theorem 20 (many signatures).** Let the verifier have fixed queries, and let $\gamma_0\ge 2$ and $`0<\delta<\alpha'`$. Put $\ell''=(\alpha'(\ell+2)+1)\ln 2$, in nats, and $s_0=\ell''/((\gamma_0-1)\ln 2)$. Take the scales of Section 6 with $r=\lceil 2q\max(1,s_0)/\delta\rceil$. Then there are $\iota_j\ge 0$ with

```math
\sum_j\big(\zeta_j+(\gamma_0-1)\ln 2\cdot\iota_j\big)\le\ell''
```

such that the following holds for every $`j<J`$ and every $\gamma$ with $\gamma_2>0$. Take the forger of Lemma 5 with $n_j$ signatures, $d=n_jr/2$, $\alpha_0=\alpha'-\delta$ and $`\alpha_0h=(\bar{B}_j+\iota_j+2)\ln 2`$. With $v(8v2^{\gamma_0}+2)$ more queries, it wins with probability at least $0.3\alpha_Vp$.

*Proof.* For fixed $(H_0,m,\sigma)$, apply Lemma 18 to the verifier's cells outside $D_0$, so that $\tilde{V}=(V\cap D_0)\cup I$. Give weight $\frac{1}{2}$ to $\bot$, weight $2^{(\gamma_0-1)|I|-\ell-3}$ to each accepting record, and 0 to the rest. By Lemma 18(a), $\mathbb{E}Z_u\le 1$, and so

```math
0\le\Psi(1,0)\le\ell''-(\gamma_0-1)\ln 2\cdot\mathbb{E}[A|I|].
```

This gives the bound on the sum, with $\iota_j=\mathbb{E}[A\cdot|I\cap\text{window }j|]$.

Repeat the proof of Theorem 16 with $\tilde{V}$ for $V$, and with a fair coloring of $`\mathrm{dom}\,F`$. In $\mathcal{G}$, the cells of $B$ and $`\mathrm{dom}\,G\setminus S`$ are red, while $`S\cap\mathrm{dom}\,G`$ and the window cells of each run's $I$ are blue. Since $\mathbb{E}[A|I|]\le s_0$ and $D_i^{+}$ misses $D_0$, a run is good with probability at least $\alpha'-2qs_0/r$. In the repair take $M=\lceil 8v2^{\gamma_0}\rceil$, and note that $\frac{7}{8}(1-\frac{1}{e})-\frac{1}{4}>0.3$. ∎

**Corollary 21 (length with fixed queries).** Let the verifier have fixed queries.

(i) If $q,q_G\le\lambda^{O(1)}$, $\alpha\ge\frac{1}{2}$, $|\mathcal{M}|\ge 2^{\lambda}$ and $\ell=o(\lambda^3/\log\lambda)$, then a late forger with $2^{o(\lambda)}$ signatures and queries wins with probability at least $1/250$.

(ii) For a deterministic verifier, under the hypotheses of Corollary 17(ii),

```math
\ell\,\log(q\ell/\lambda)\ge(1-o(1))\,\lambda\,(\xi-\log q_G)\Big(\lambda-\frac{\xi+\log q_G}{2}\Big).
```

(iii) If the conditions on $\xi$ in (ii) are replaced by $Q=2(q+q_G)$ and $\log(qq_G)=o(\lambda)$, then $\ell\ge(1-o(1))\lambda^2$. Here $\lambda$-bit messages suffice.

*Proof.* If $\gamma\le\gamma_0$, then $\gamma_2\le(\gamma_0-1)\ln 2$, and so $`\sum_j\gamma_2(\bar{B}_j+\iota_j)\le\ell''+2J`$. For (i), take $\alpha_V=\frac{1}{4}$, $\delta=\frac{1}{8}$, $\gamma=\gamma_0=(\ell\log\lambda)^{1/3}+O(\log\lambda)$, $J=\lceil\gamma/\log r\rceil$ and $p=\alpha_0/2\ge\frac{1}{16}$.

For the other parts we may assume $\ell\le\lambda^3$, so that $\log r=O(\log q)$. Take $\gamma_0=\lambda-O(\log q)$, and argue as for Corollary 17(ii). The resulting inequality gives $\ell\ge\lambda$, so the steps are now $(1+o(1))\log(q\ell/\lambda)$. This proves (ii), and $J=1$ gives (iii). ∎

## 8. Trees that meet the bounds

Redraws help a forger when a check is spread over several cells, which it can win one at a time. In the two trees below, each check rests on a single cell, so a redraw is worth no more than a new guess. We prove them secure in the late game, and hence in the plain game, against forgers that choose their messages adaptively.

In both, values have $\lambda_0$ bits, and the secret key is a seed $\mathsf{sd}$ of that length. Every query carries a tag for its kind and its position in the tree.

The game has one key. The lower bounds hold for many keys too, since a forger can ignore all but one. The trees need a change, because their tags do not name the key. With $q_G$ queries a forger computes the public key of a guessed seed, and compares it with all $U$ keys at once. So let every tag also carry a public label that differs between keys. Each query then concerns one key. For $Q$ signatures under each key, the proofs below give the same bounds, with only the last term multiplied by $U$.

### The subset tree

This tree keeps the number of queries low, and pays with long signatures. Its nodes are the strings over $[b]$ of length below $L$, where $b$ is a power of 2 and $\lambda_0\ge\max(k,L)\log b$. Each node has $b$ *slots*, and a slot is the one-time key of Section 1. It has $k$ groups of $b$ secrets $f(\mathsf{sd},\text{position})$, each with the hash $f(\text{position},\text{secret})$, and it signs a digest in $[b]^k$ by opening one secret per group. A node's key lists its $kb^2$ hashes, and $pk$ is the root's key.

To sign $m$, read a salt and an index in $[b]^L$ from $f(\mathsf{sd},m)$, under two tags. The index names a path of $L$ slots. The last slot signs the digest $f(\text{salt},\text{index},m)$, and every other slot signs $f(\text{child},\text{key of child})$. The signature lists the salt, index, digests, keys and opened secrets. So the verifier has fixed queries, and the scheme is perfectly complete. We have $v=L(k+1)$ and $q_G=2kb^2$, and signing takes at most $L(2kb^2+1)+2$ queries.

Indices are random, so a last slot may sign several digests. With $L_0$ spare levels, it is unlikely that any signs more than the $r_0$ below.

**Proposition 22 (the subset tree).** Let $`1\le L_0<L`$, $r_0=\lceil(L+k)/L_0\rceil$ and $Q\le b^{L-L_0}$. A late forger with $Q$ signatures and $t$ queries wins with probability at most

```math
(t+v)\big(2^{1-\lambda_0}+(r_0/b)^k\big)+b^{-k-1}.
```

*Proof.* The forger is late, so all signing reads the oracle's first values $f_0$. Count the final verifier's queries with the forger's, and note that a restore makes no new value. Some digests *cover* another if together they open all of its secrets. There are seven bad events.

- A query's cell contains (1) the seed, (2) a message and its salt, before that message is signed, or (3) an unopened secret at its position.
- (4) A hash cell returns the honest hash of its own position, other than as $f_0$ at the true secret.
- (5) A child's digest cell, with a dishonest key, returns that child's honest digest.
- (6) A digest cell of a message that is never signed returns a digest covered by those signed at the cell's index.
- (7) More than $r_0$ signed messages share an index.

Pass to a game that draws the honest values first, with a list of $r_0$ digests for each index, handed out in order. It is the same game until (1), (2), (3) or (7) happens. In it, the seed, the unused salts and the unopened secrets are uniform given what the forger sees. Any value that is not honest is uniform and independent of the honest values and the lists, and a list covers at most a fraction $(r_0/b)^k$ of all digests. Each query has just one kind, so it causes a bad event with probability at most $2^{1-\lambda_0}+(r_0/b)^k$. Event (7) has probability at most $b^L\binom{Q}{r_0+1}b^{-L(r_0+1)}\le b^{-k-1}$.

In a forgery, take the deepest node down to which all listed keys are honest. If its slot opens a position that the signer never opened, then (3) or (4) happened. Otherwise an inner slot repeats the honest digest for a dishonest key, which is (5), or the last slot gives (6). We never examine the slots above that node, so redrawing an honest key's digest gains nothing. ∎

If $\lambda_0>k\log b$, the security level is therefore $k\log(b/r_0)-\log(v+1)-2$, where $\log b=\frac{1}{2}\log(q/v)-O(1)$. Three choices of shape show how tight Sections 4 and 5 are.

- *The constant in (a).* Take $L_0=\lceil L/\log\lambda\rceil$ and $L,k\to\infty$. If $Q\le 2^{\lambda}$ and $\log(q/v)\gg\log(\lambda\log\lambda/\log Q)$, then $v\log^2(q/v)=(4+o(1))\lambda\log Q$, where Theorem 13 has 2.
- *The orders of (a) and (b).* Take $k=L=2L_0$. At $Q=2^{\lambda}$, any $b\ge 8$ meets the order of (a), and with $b=8$ every algorithm makes $O(\lambda^2)$ queries, which meets (b).
- *The exponent of Corollary 7.* Take $L=k$ and $L_0=1$. If $v\to\infty$ and $\log v=o(\log q)$, the tree withstands $q^{(1/2-o(1))\sqrt{v}}$ signatures and queries, where the corollary has $1/\sqrt{2}$ in place of $1/2$.

Chayet et al. ask for a general forger of cost $2^{O(v)}q^{O(1)}$. The third shape rules one out for $1\ll v\ll\log^2q$, in either game. For $v\ge\log^2q$, Corollary 7 gives one in the late game.

### The chain tree

For short signatures we use the layout of SPHINCS+, which [Bernstein et al.](https://eprint.iacr.org/2019/1086) designed and FIPS 205 standardizes as SLH-DSA. It has Winternitz chains under Merkle trees, with a few-time FORS key at the bottom. The [stateless mode of SHRINCS](../../../000011-bitcoin-upgrade/11-shrincs.md#the-stateless-mode) has the same layout, with 5,777-byte signatures for up to $2^{40}$ messages. Our encodings and parameters are chosen for asymptotic length; Proposition 23 does not cover the parameter sets of SLH-DSA or SHRINCS. In those schemes the digest also picks the FORS key, while here the signature names it. A forger can then target the most-used key, so the proof [needs larger groups of secrets](../../code/signing/signature-redraw-floors/checks/finite_sizes.out) than those sets have. Its limit on signatures, $2^{36}$ at the shape of SHRINCS, is also below what most of them allow.

The tree has $L$ levels and an arity $a$ that is a power of 2, and a message gets its salt as before. Its index in $[a]^L$ is read from $f(\mathsf{sd},m)$ under as many tags as it needs. A slot has $k$ hash chains of $w$ steps, each starting from a secret. Their ends hash to a leaf, and a node's $a$ leaves hash to a Merkle root, so $q_G=O(akw)$. To sign the root below it, a slot opens each chain at some depth from its end. The depths come from an injection of $`\{0,1\}^{\lambda_0}`$ into an antichain of $[0,w]^k$, so any other root needs a deeper value on some chain.

Put $r_0=L+\lceil\lambda_0/\log a\rceil$. Below the last slot hangs a key of $k'=\lceil\lambda_0/\log r_0\rceil$ groups of $b$ secrets, where $b$ is the power of 2 in $[r_0^2,2r_0^2)$. Each group has a Merkle tree, and the key's root is the hash of their $k'$ roots. The signature lists the salt and the index. The message's digest $f(\text{salt},\text{index},m)$ opens one secret per group, and must come from a single cell of $k'\log b\approx 2\lambda_0$ bits. With $\lambda_0$-bit cells, the security level would lose a constant factor.

**Proposition 23 (the chain tree).** A late forger with $Q\le a^{L-1}$ signatures and $t$ queries wins with probability at most $(t+v)2^{1-\lambda_0}+2^{-\lambda_0}$. Level $\lambda$ can be reached at the following costs.

(i) *Adaptive verifier.* Use the largest set of depth vectors with a constant sum. If $\log a\log w\ll\log Q=O(\lambda)$ and $w\to\infty$, then $k=(1+o(1))\lambda_0/\log w$ and

```math
\ell=(1+o(1))\frac{\lambda^2\log Q}{\log a\log w},\qquad v=O(Lkw+\lambda),\qquad q=O(Lakw+\lambda^3).
```

(ii) *Fixed queries.* Use the depths that add up to $k$, with $w=\lceil 2\log k\rceil$, and list in the signature every value that the verifier computes. If $\log a\ll\log Q=O(\lambda)$, then

```math
\ell=(1+o(1))\frac{\lambda^2\log Q}{\log a},\qquad q=O(La\lambda\log\lambda+\lambda^3).
```

(iii) *One signature.* A single slot, with its leaf as $pk$ and the digest $f(\text{salt},m)$, is a one-time key that also withstands early redraws. With the encoding of (i), $w\to\infty$ and $\log w=o(\lambda)$, it has $|pk|+\ell=(1+o(1))\lambda^2/\log w$. In the form of (ii), it has $(1+o(1))\lambda^2$.

*Proof.* Call an honest value *opened* if $pk$ or a signature lists it, or if it is the first value of an honest cell whose whole input is opened. As before, the other honest values are independent and uniform given the opened ones. Add two bad events: a query at an honest cell with some unopened value in its input, and a query at a dishonest cell that returns the honest value of its position. Without these, a computed value that is honest comes from the honest cell, redrawn or not, and so from honest inputs. Working back from $pk$, the values that a forgery opens in the top slot are honest. If their depths were not ones that the signer opened there, the verifier would query an unopened cell on some chain. So the root below is honest, and so on down the tree. At the bottom the digest must be covered, which has probability at most $(r_0/b)^{k'}\le 2^{-\lambda_0}$ per query.

For the costs, take $\lambda_0=\lceil\lambda+\log(v+1)+2\rceil$. In (i) there are at least $(w+1)^k/(kw+1)$ depth vectors. In (ii), a slot lists $2k$ chain values and has $(1-o(1))\binom{2k-1}{k}=2^{2k-O(\log k)}$ vectors, so $k\approx\lambda/2$. In (iii), every cell that the signer reads contains a value that stays unseen until the signature is out, so the forger cannot find it to redraw early. ∎

So Theorem 19 is sharp, even against early redraws. With a budget of $q_G\le q=\lambda^{\kappa}$ queries, for a constant $\kappa\ge 3$, the chain trees and the lower bounds settle the order of the least length. An adaptive verifier gains exactly one logarithm. At $Q=2^{\lambda}$ the budget $\lambda^3$ is enough, because an arity $a=\lambda^{\Omega(1)}$ makes $r_0=O(\lambda/\log\lambda)$, and the key below the last slot then takes only $O(k'b)=O(\lambda^3/\log^3\lambda)$ queries.

| Deterministic verifier | Key and signature, $Q=1$ | Signature, $Q=2^{\lambda}$ |
|-|-|-|
| Adaptive | $\Theta(\lambda^2/\log\lambda)$ | $\Theta(\lambda^3/\log^2\lambda)$ |
| Fixed queries | $(1+o(1))\lambda^2$ | $\Theta(\lambda^3/\log\lambda)$ |

In the last entry, Corollary 21(ii) is a factor $2(\kappa+2)/(\kappa-2)$ below the tree, and Conjecture C of [the supplement](signature-redraw-floors-anytime.md) would bring that to $2+o(1)$. Within the ranges of Proposition 23, the constants do match if $\log Q=o(\lambda)$ and $q\ge q_G$ is superpolynomial, and for an adaptive verifier also $v=q^{o(1)}$.

### What the game leaves out

A small change to our subset tree separates the late game from the plain one. Read each of the $k$ symbols of the message's digest from its own cell. The tree stays secure in the plain game. But a late forger can reuse a signature for a new message, by redrawing each cell until it shows the old symbol, which takes about $kb$ redraws. Other checks whose strength is a product over several cells may lose the product in the same way, and we know no general way to turn security in the plain game into security in the late game.

With early redraws, $q^{O(1)}$ signatures and queries forge even our unchanged subset tree. The forger redraws one digest and asks for the same message again, until the slot above has opened all its secrets. [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) force the same kind of reuse with faults. Theorem A of the supplement gives a forger of cost $(q+q_G)^{O(1)}$ for a broad class of deterministic signers. Outside that class, it is open whether any stateless scheme of constant completeness for long messages withstands early redraws beyond that many signatures.

## 9. Extensions and open problems

We now relax the hypotheses one at a time, to see what remains of the bounds.

### State (a sketch)

A stateful signer can spread the work of building a large table over many earlier signatures, so it needs no tall tree. Let period $j$ sign $2^j$ messages, from a table of one-time keys that was built during period $j-1$. [Malkin, Micciancio and Miner](https://eprint.iacr.org/2001/034) use such doubling periods for forward-secure signatures. Give table $j$ two more slots, each with $\lceil\lambda/j\rceil$ groups of $2^j$ secrets, which certify tables $2j$ and $2j+1$. The verifier follows the tables $j,\lfloor j/2\rfloor,\ldots,1$, so its costs form a geometric series.

If the signature lists these tables, each algorithm makes $O(\lambda)$ queries for every $Q\le 2^{\lambda}$. With Merkle roots and listed paths instead, $O(\lambda\log\lambda)$ queries and signature values suffice, which beats (a) to (d) at $Q=2^{\lambda}$. The state is a counter and $O(\lambda Q)$ values, and security is lost if the counter repeats.

### A counter alone

Suppose that the signer, but not the verifier, is also told the number $i\le Q$ of each signing query. The forger asks for $N=\sqrt{Q}/\lambda$ uniform messages at uniform numbers. At all other numbers it asks for one fixed message, and ignores the signatures. Two of the $N$ numbers collide with probability at most $1/(2\lambda^2)$, far below our forgers' success of $\Omega(1/\lambda)$. Otherwise the forger faces the stateless scheme whose signer draws $i$ at random. So (a) to (d) hold with $\log Q$ halved.

### Large key generation

As $\log q_G$ approaches $\lambda$, Corollary 21(ii) has few scales left, and little to spend on planting. For a deterministic verifier with fixed queries, we can instead follow Chayet et al., and use the hitting lemma to reduce to a verifier with few queries.

Take $\tilde{V}$ as in Theorem 20, and $s=\min(v,\lceil(\ell+1+\log\frac{1}{\delta})/\gamma_0\rceil)$. By Lemma 18(a), counting the runs with $|I|>s$ as rejecting loses less than $\delta$ of completeness. If $n_0\ge q_G\Lambda/(\eta s)$, the cells of $D_0$ have ranks that cost nothing. So Theorem 6 holds with $\tilde{V}$ in $W_i$, with $s$ for $v$ in $\theta$, $\psi$, $h_0$ and $\Xi$, and with the repair at the end. At level $\lambda$, with perfect completeness, $|\mathcal{M}|\ge 2^{2\lambda}$, $\lambda\le q$ and $\log^2q=o(\lambda)$, this gives

```math
\ell\ge(2-o(1))\frac{\lambda^2J}{\log^2q},\qquad J=\log\frac{\min(Q,2^{\lambda})}{\max(1,q_G)}-O(\log q).
```

### Few messages

Lemma 5 asks for many messages so that a winning try is unlikely to use a signed one. A forger that avoids used messages from the start needs far fewer. Theorem 8 then takes $N'$ signatures, where $N'+1\ge 6qN(h_0+2)/\alpha$, and only $|\mathcal{M}|\ge N+N'$. It has $\alpha_0=\frac{3}{4}\alpha$ and $h=h_0+1+\ln(4/\alpha)$.

To see this, draw distinct messages for $N'$ signed runs and $N$ unasked ones. Let $H_i$ hold $H_0$, the list of signed messages and $i$ unasked runs. Put $U_i=D_i$, and let fresh runs avoid the used messages. Call unasked run $i$ good if it accepts and the signed runs showed all of $`V_i\cap D_{i-1}`$. Run $i$ and the signed runs are exchangeable, and a cell that exactly one of them shows singles out one run. So the second condition fails with probability at most $3qN/(N'+1)\le\alpha/(2h_0+4)$. Now follow the proof of Theorem 8 with $c_i=\alpha/4$ and $`c'_i=1-\alpha/4`$, and with a signed run as the common $\rho$.

### Randomized verifiers

Suppose that the verifier's randomness may choose its queries. If we put it into $\rho$ and the records, the bounds on $`\beta_i^{*}`$ in Sections 4 to 6 stand. But the final verifier uses new randomness, so a try that verifies once may not win. The forger therefore makes a single try, and we compare its queries with its small probability of success.

Given $`\beta_i^{*}\ge\varepsilon`$, it runs $\mathsf{Sign}$ as in Lemma 2, and then redraws the cells that the verifier is likely to read. Imagine new draws for all cells that are neither in the invented history nor already redrawn in this try. While the verifier would read one of them with probability above $\varepsilon_1=\varepsilon/(4q_G+4qN)$, the forger redraws that cell. From any point, at most $v/\varepsilon_1$ more redraws are expected, so a cap of $\lceil 2v/\varepsilon_1\rceil\lceil\log(4/\varepsilon)\rceil$ is reached with probability at most $\varepsilon/4$. The verifier then reads a leftover cell of the true history with probability at most $\varepsilon/4$. So if $|\mathcal{M}|\ge 4N/\varepsilon$, the forger wins with probability at least $\varepsilon/4$.

Now let the completeness be constant. The forger's queries divided by its success are at most $(qh)^{O(1)}N(2^{\gamma}+e^h)e^h$. Take level $\lambda$ for $Q=2^{\lambda}$ signatures, with $\lambda\le q$, $\log(qq_G)=o(\lambda)$ and $|\mathcal{M}|\ge 2^{\lambda}$. Then for every verifier:

- $v\ge(\frac{1}{4}-o(1))\lambda^2/\log^2q$ if $\log^2q=o(\lambda)$, by Theorem 8 with $\Lambda=2h$.
- $\ell\ge(\frac{1}{54}-o(1))\lambda^3/\log^2q$, by Theorem 16 with $\log N=\gamma=\lambda/3$.
- $q=\Omega(\lambda\log Q)$ if $q_G\le q$, by Theorem 12, once we make its forger first redraw the planted cells of the runs that it forgets.

The high success of Corollary 7 does not carry over, as the following sketch shows. In the subset tree with $k=b=\lambda_0^3$ and $L\le\lambda_0/\log b$, encode each $\lambda_0$-bit digest by a Reed–Solomon code, and check one random group per level. Then $v=2L$, and success stays $o(1)$ up to $q^{\Omega(v)}$ signatures and queries.

### Open problems

- Where between 2 and 4 is the best constant in (a)?
- How many queries are needed in all when $\log Q\ll\sqrt{\lambda}$? Section B of [the supplement](signature-redraw-floors-anytime.md) gives schemes with $O(\lambda(\log Q+\min(Q,\sqrt{\lambda})))$ queries, and shows that this is optimal up to a factor of $O(\log^{3/2}\lambda)$.
- How short can a many-time signature be when $\log Q$ is below $\log a\log w$? The chain tree's bottom key alone takes more than $\lambda^2$ bits, and Section D of the supplement sketches two schemes below that.
- Does Corollary 17(i) hold for every randomized verifier? Does Section 7 hold for those whose randomness picks their queries in advance?
- What holds for ideal ciphers, or when the honest parties are quantum? Barak and Mahmoody extend their one-time bound to ideal ciphers and random permutations, losing a constant factor in the number of queries (their Theorem 6.1).

## 10. The plain game

Our forgers rely on redraws to make each try behave like a new run. [A companion page](plain-signature-floors.md) does without them, for stateless signers, deterministic verifiers and long messages.

With $q_G\le q$ and perfect completeness, Proposition 9 of that page gives a forger that wins with constant probability using $q^{O(v^{2/3})}$ signatures and queries. When public data tell which of the verifier's cells were read earlier, this improves to $q^{O(\sqrt{v})}$. Its longer argument reaches $q^{O(\sqrt{v})}$ without such data. Up to a constant in the exponent, this is Chayet et al.'s conjecture. With fixed queries, polynomial cost and $2^{\Omega(\lambda)}$ signatures, that page proves a length of $\Omega(\lambda^3/\log^2\lambda)$ bits, a factor of $\log\lambda$ below (d). Its bound on total queries is the same factor below (b).

## 11. Prior work

[Barak and Mahmoody](https://eprint.iacr.org/2008/033) forge from one signature with about $q^2\binom{q}{v}$ queries (their Theorem 6.11). Their Section 8 conjectures, for the stateless schemes of their Definition 3.5, that $Q$ signatures need $\Omega(\lambda\log Q)$ queries in all. Our fair coloring plays the part that [Bollobás](https://doi.org/10.1007/bf01904851)'s set-pair inequality plays in their Claim 4.7.

[Chayet et al.](https://eprint.iacr.org/2026/2237) combine that forger with the hitting lemma of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178), for salted soundness and fixed queries. Their Theorem 1.1 gives $\Omega(\lambda^2/\log\lambda)$ bits for a one-time key and signature together, and for a many-time signature alone. Their forgers redraw only after the last signature (Algorithm 4.12 and Claim 4.18), so these bounds hold in the late game. Theorem 19 and Corollary 21(iii) remove the logarithm, the second for perfect completeness and a deterministic verifier. Under their own hypotheses, completeness $\frac{1}{2}$ and a randomized decision, Corollary 21(i) contains their many-time bound. They drop the public key from that bound by conditioning on the view of key generation (their Claim 4.9 and Section 4.3), as Theorem 20 does. Their Theorem 1.2 assumes Conjecture 5.9 at $\lfloor\sqrt{v}\rfloor$, polynomial $q$ and $\alpha\ge\frac{1}{2}$. For $\ell=o(\lambda^3/\log^2\lambda)$, it gives a forger with $2^{o(\lambda)}$ queries and success $\Omega(1/(\lambda v))$. Corollary 21(i) is a bound of this kind, also for fixed queries, that needs no conjecture and reaches longer signatures. They also ask about adaptive verifiers, which Section 6 takes up, and about the plain game.

In the plain game, known schemes already reach the orders in the table of Section 8 for $Q=1$, and for an adaptive verifier at $Q=2^{\lambda}$, as Section 1.2 of Chayet et al. surveys. Lamport's signatures have length $O(\lambda^2)$, and Winternitz chains give $O(\lambda^2/\log\lambda)$. The certification tree of [Naor and Yung](https://doi.org/10.1145/73007.73011), with polynomial arity and Winternitz keys, gives $O(\lambda^3/\log^2\lambda)$. The same section lists earlier bounds for restricted families of one-time signatures. [Bleichenbacher and Maurer](https://doi.org/10.1007/3-540-48658-5_9) introduce a graph model, and prove optimality results in it for [graphs](https://doi.org/10.1007/bfb0034843) and for [trees](https://doi.org/10.1007/3-540-60922-9_30). [Biçakçı, Tsudik and Tung](https://doi.org/10.1016/s1389-1286%2803%2900285-8) trade signing cost against verification cost for keys that open a subset of their secrets. [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) bound the verifier's work on hash chains at a given length.

Our other tools have close relatives too.

- Cutting the past into growing stretches, and encoding what each reveals as in Lemma 3, is in the spirit of [Fredman and Saks](https://doi.org/10.1145/73007.73040)'s chronogram method. See the lower bounds of Persiano and Yeo for differentially private [RAMs](https://eprint.iacr.org/2018/1051) and [data structures](https://eprint.iacr.org/2022/1553), and of [Larsen, Malkin, Weinstein and Yeo](https://eprint.iacr.org/2019/377) for oblivious near-neighbor search.
- Pinned cells resemble the presampling of [Unruh](https://eprint.iacr.org/2007/168), which [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) sharpen. There, short advice about an oracle is traded for a few fixed cells.
- The pieces of Lemma 18 form a density-restoring partition, a tool that [Mao and Zhang](https://eprint.iacr.org/2025/2049) also apply to random oracles.
- The constant-sum encoding of Proposition 23(i) is due to [Bos and Chaum](https://doi.org/10.1007/3-540-48071-4_1) in the binary case, and to [Vaudenay](https://doi.org/10.1007/978-3-7091-2786-5_19) for longer chains. [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) show that no antichain is larger (their Theorem 3). Depths with a small sum, as in (ii), are Construction 4 of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889).

## 12. Lean and code

[The Lean proofs](../../lean/signing/signature-redraw-floors) use a narrower model. Cells and randomness are finite, algorithms are decision trees, and $q$ is at least the sum of the depths of $\mathsf{Sign}$ and $\mathsf{Ver}$. In that model they cover the following, in places by different proofs.

- *The main theorem.* The lower bounds (a) to (e), and trees that meet their hypotheses. At $Q=2^{\lambda}$, subset trees reach the orders of (a) and (b), and chain trees with explicit parameters those of (c) and (d) for every polynomial $q\ge\lambda^3$. A single slot shows that (e) is sharp. The proofs of the lower bounds take thresholds on $\lambda$ above $e^{40000}$, and these chain trees and the slot start at $\lambda=4^{13}$. At level 128 the proofs give the chain tree, the slot and the bound $v\ge 19$ of Section 1.
- *Queries.* Theorem 6, the explicit bound of Corollary 7, Corollary 9, and Lemmas 10 and 11. Also Theorems 8 and 12 and the first claim of Theorem 13, whose second claim enters as (a), with the first choice of $(p,\varepsilon)$ in Lemma 5.
- *Length.* Theorems 16 and 20, for randomized decisions too, and Corollaries 17(i) and 21(i). Lemma 18, Theorem 19 with its last claim for deterministic verifiers, and the bound for large key generation in finite form.
- *Trees.* Propositions 22 and 23, with the costs in (i) to (iii) as upper bounds, and with early redraws in (iii). The chain tree reads its index from a single answer.

Everything else, on this page and in the supplement, is argued on paper. That includes the eased hypotheses of Section 1, the trees for many keys, the asymptotic claims of Corollary 7, the wider ranges of $q$ and $q_G$ in Theorem 13 and Corollaries 17(ii) and 21(ii), Corollary 21(iii), the rest of Section 9 and the examples that separate the games.

[A few scripts](../../code/signing/signature-redraw-floors) evaluate the constants and the finite bounds, and test steps of the proofs on toy schemes.
