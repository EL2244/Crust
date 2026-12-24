# What it costs to heal an exposed nullifier

A wallet hands out a transaction and it is *dropped*: it expires, or miners censor it. The coin, or *note*, is still unspent, but its *nullifier*, the value that would mark it as spent, has now been seen. In Zerocash a note has one nullifier for life, so whoever saw the dropped transaction will recognize the retry. We say that a scheme *heals* if a later retry shows nullifiers that cannot be linked to the exposed one.

Healing becomes possible when nullifiers change with time, like the evolving nullifiers that [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose. Divide the chain into *epochs*, here of 3.6 days ([Chapter 5](../../05-sets.md) has the background). In our [recursive design](../systems/recursive-design.md), a ledger of hash-based proofs that anyone can merge, a spend shows two nullifiers. One belongs to the epoch of the spend's *anchor*, the ledger state that it is proved against, and the other to the next epoch. A retry anchored two epochs later shows a fresh pair, but proving that the note is unspent takes work linear in its age. Our [routed nullifiers](routed-nullifiers.md) make the opposite trade, by reusing each value over a run of epochs. Seven lookups clear a note that is 252 epochs old, but healing can take 129 epochs.

Can a scheme have both quick healing and cheap lookups? This page gives lower bounds. The main one is for a note that is checked alone, with nullifiers made by a pseudorandom function (PRF). Under any public index of the nullifiers, the bits that a spend sends must grow with the note's age divided by the healing time, unless it downloads about one bit for each spend made during the note's life.

## Every version has to be ruled out

Take a scheme that heals in two epochs, and a note that is six epochs old. Its owner could have handed out a spend in epoch 1, a retry in epoch 3 and another in epoch 5. Call what each attempt would publish a *version*. Any one of the three could have been mined, so a spend today has to show that none of them was. This is so even if the owner never tried to spend, since nobody can take the owner's word for that.

With one nullifier for life, the three versions would coincide, and one lookup in a table of past nullifiers would settle the matter. With healing they look like three unrelated random strings. Whoever indexes the chain cannot make them land in the same small bucket, since that would link them. So the spend has to point to three places.

How many bits does pointing take? Suppose that $N$ other notes were spent during this note's life, each leaving one *entry* on chain, and that our spend downloads $b$ bits. That is enough to learn about something like $b$ of the entries, a fraction $b/N$. Steering the download to the right fraction takes about $\log_2(N/b)$ bits, and independent versions cannot share those bits.

Theorem 1 makes this argument exact, for any public index of the entries and any number of rounds. (Proofs, signatures, value commitments and ciphertexts are not part of an entry, and the index may not use them.) If the note has $T$ statistically independent versions and errors are negligible, the spend has to send $a$ bits, where

```math
a+1\gtrsim T\left(\log_2\frac{1.44\,N}{b}-1\right).
```

For a scheme that heals in $h$ epochs, $T$ is about the note's age divided by $h$. A simple scheme comes within 3.3 bits per version of the bound (Proposition 3).

## What the bound comes to

The figures here are for two loads, with two entries per transaction and errors of $2^{-128}$. Section 9 gives their inputs, and [a script](../../code/sets/healing-exposed-nullifiers/bounds.py) computes them.

First, insist on healing in two epochs. A year-old note then has 51 independent versions, and the obvious scheme makes 51 lookups. Suppose that the index is a memory of 96-byte cells, with 35-bit addresses at the lower load and 44-bit addresses at the higher. For one note alone, with no other download, the best possible index could save at most about half of those reads.

| Lower bound on reads per note | 100 transactions per second | 50,000 per second |
| --- | --- | --- |
| One note alone | 26 | 31 |
| One note, after downloading a 5 MB table | 10 | 19 |
| A block's spends, checked together | 8.1 | 6.8 |
| An epoch's spends, checked together | 0.09 | 0.09 |

The last two rows, for batches of year-old notes, show where the bound gives way. Notes that are checked together share their download, and a helper with enough of them can afford to read every entry once.

Second, keep the traffic of routed nullifiers and ask how quickly a scheme could heal. Their seven lookups send 170 bits at the lower load and 232 at the higher, and receive about 33 and 40 kB. We give the same bits and 35 kB to a note of the same age, 252 epochs, whose versions do not depend on what others put on chain.

| Healing time, in epochs | 100 transactions per second | 50,000 per second |
| --- | --- | --- |
| Routed nullifiers | 129 | 129 |
| Lower bound, if the spend sends only fixed fingerprints of its versions, in one round (Theorem 2(a)) | 35 | 36 |
| The adaptive scheme of Proposition 3(b) | 28 | 32 |
| Lower bound, for any queries (Theorem 1) | 22 | 27 |

So on that budget a scheme could heal at best five or six times as fast as routed nullifiers, which is still far from two epochs. The adaptive scheme, the simple one mentioned above, beats the one-round bound by taking several rounds. It serves only to show how tight Theorem 1 is. Its answers are not authenticated, its costs are entropies rather than worst-case lengths, and it changes version on a schedule that starts at the note's first epoch.

Its lookups are also less private. Routed nullifiers never look up a value that the spend then publishes. Here a version lasts 28 or 32 epochs, so a spend partway through that run must look up the very version that it publishes, and sends 18 or 27 bits of it. Validators could check the run themselves, but they would then hold that many epochs of entries, against at most four for routed nullifiers.

## Trying to get around it

The other results each take up a natural way of trying to do better.

- **Let validators remember, or hide the queries.** A state that settles the question with no query must be as large as a Bloom-style filter of all $N$ entries, about $N\log_2(1/\varepsilon)$ bits if honest spends fail with probability $\varepsilon$. So must the download, if the queries are to reveal nothing, statistically, about any version (Theorem 2).
- **Send a seed.** A wallet can keep its own message short by handing a server the seed of its versions, but then the server has to do the reading. Suppose that the versions are made with a random oracle alone and do not depend on the chain, and that honest parties are classical. Then the year-old note still needs 24 or 29 reads, in place of 26 or 31 (Theorem 5, at the query counts assumed in Section 9).
- **Use stronger cryptography.** Asymptotically, beating the bound noticeably with one query of logarithmic length would imply key agreement (Theorem 6), which is no obstacle to a design that puts public-key structure in its entries. But suppose that the index is *local*: each entry changes few cells, and each cell depends on a small share of the entries. Then $D$ dropped versions that heal cost $D$ reads, under any assumption (Theorem 7).
- **Publish more, and read less.** If a wallet's lookups must not give away what it will publish later, the bits published and the bits sent trade off against the number of epochs covered (Theorem 8). This bound is far from binding at the parameters of routed nullifiers.
- **Heal at once.** A retry can be linked if it comes sooner than the dropped spend's life in the mempool plus the retry's *evidence lag*, the stretch of recent blocks that its proof of absence does not cover (Theorem 10). At the parameters of routed nullifiers that is 0.875 epoch.
- **Commit first and reveal later.** A spend could take $r$ messages, mined one after another. If it is always the same message that moves the value, the lookup bounds apply to the messages up to that one, provided that they can be proved without earlier attempts (Theorem 11). If the scheme hides which message it is, a censor can guess. Against a scheme that only looks up fixed fingerprints, and fewer of them than the age divided by $h$, the guess exposes a reused fingerprint with probability $1/r$ (Theorem 12).
- **Charge for the first message.** If a dropped first message would have paid a fee out of the note, and could still have been mined in a block that the retry's evidence does not cover, then an unlinkable retry forfeits the fee all the same (Theorem 10(c)).

All of these count bits, reads and hash calls outside any circuit, or blocks of waiting. None bounds proving time, verification time or recursion, and none shows that a proof is needed for every epoch. Each has its model, and Section 10 sketches ways to leave them: batching, public-key structure with an index that is not local, replacing the note by a spend to self, allowing only a few heals, and others.

## 1. Notation and tools

All spaces are finite, and $\log$ is base 2. We write $H$, $I$ and $\mathrm{KL}$ for entropy, mutual information and relative entropy, all in bits, and $\mathrm{TV}$ for total variation distance. The binary entropy and binary divergence are

```math
H_2(x)=-x\log x-(1-x)\log(1-x),\qquad d(x\Vert y)=x\log\frac{x}{y}+(1-x)\log\frac{1-x}{1-y}.
```

Two distributions are $\delta$-*close* for a class of tests if no test in the class accepts them with probabilities more than $\delta$ apart. The security parameter is $\lambda$.

We also need $\varphi(x)=x\ln x-x+1$, with $\varphi(0)=1$. It lets us write a relative entropy as a sum of non-negative terms, so that we may drop some or reweight them. Put $`c_{\tau}=\varphi(\tau)/\ln 2`$. Then $`c_{1/2}=0.221`$, and $`c_{\tau}\to 1.4427`$ as $\tau\to 0$, which is the 1.44 in the bound above.

The proofs use the chain rule, data processing, the log-sum inequality $\mathrm{E}[w\log(w/\beta)]\ge\mathrm{E}[w]\log(\mathrm{E}[w]/\mathrm{E}[\beta])$ for $w,\beta\ge 0$, and the following standard facts.

**Lemma 1 (tools).**

- (a) $\varphi\ge 0$, and $\varphi$ decreases on $[0,1]$. If $g$ is a probability density with respect to $\nu$, then $`\mathrm{KL}(g\nu\Vert\nu)=\mathrm{E}_{\nu}\varphi(g)/\ln 2`$.
- (b) $d(x\Vert y)\ge x\log(1/y)-H_2(x)$. The function $d$ is convex in $x$, and $d(x\Vert y)=d(1-x\Vert 1-y)$. If $`x'\le x<y\le y'`$, then $d(x'\Vert y')\ge d(x\Vert y)$.
- (c) If $X$ and $Y$ are independent given $Z$, then $I(X;\Pi\mid Z)\le I(X;\Pi\mid Y,Z)$.
- (d) For $`X=(X_e)_e`$ we have $\sum_eI(X_e;\Pi\mid Z)\le I(X;\Pi\mid Z)+\mathrm{TC}$. Here $\mathrm{TC}=\sum_eH(X_e\mid Z)-H(X\mid Z)$ is the *total correlation*, which is 0 if the $X_e$ are independent given $Z$.

*Proof.* (a) We have $\varphi'(x)=\ln x$ and $\varphi(1)=0$, and also $`\mathrm{E}_{\nu}[1-g]=0`$.

(b) Write $d(x\Vert y)=-H_2(x)+x\log\frac{1}{y}+(1-x)\log\frac{1}{1-y}$. This gives the first three claims, since $H_2$ is concave and symmetric. On $`x<y`$ the partial derivatives are $`\log\frac{x(1-y)}{y(1-x)}<0`$ and $\frac{y-x}{y(1-y)\ln 2}>0$.

(c) $I(X;\Pi\mid Z)\le I(X;\Pi,Y\mid Z)=I(X;\Pi\mid Y,Z)$.

(d) This is $\sum_eH(X_e\mid\Pi,Z)\ge H(X\mid\Pi,Z)$, rearranged. ∎

## 2. The planted-version game

We compare two chains. On the first, our note is unspent and all entries belong to other people. On the second, one of those entries has been replaced by a version of our note. A spend must pass on the first chain and fail on the second. One side knows the note's secret and the other holds the chain, and we ask how much they must say to each other to tell the two cases apart.

The game is information-theoretic: both sides may compute without limit, commitments are ideal, and healing must hold against tests with unlimited computation. Lemma 2(c) carries the bounds to efficient schemes whose versions come from a PRF.

### The game

**Slots and versions.** Let $C$ be a public context. Let $K$ be the secret of one note, including all the randomness of its wallet and of everyone who acts for it. There are $mT$ *slots* in time order, split into $m$ *families* of $T$ slots each. In the opening example the slots are the six epochs, and the families are the odd and the even ones.

Slot $e$ holds $n$ entries $`M_e=(M_{e,1},\ldots,M_{e,n})`$, so the whole chain $M$ has $N=nmT$. Write $`z_e=(C,M_1,\ldots,M_{e-1})`$ for what precedes slot $e$. The *version* $v_e$ is a function of $(K,z_e)$. It is the entry that the wallet hands out in slot $e$, after the versions of all earlier slots of the same family were handed out and dropped. The game is *separable* if $v_e$ is a function of $(K,C)$ alone. Finally, $R$ holds the randomness of whoever keeps the chain.

**Worlds.** Let $\nu_e$ be the distribution of $v_e$ given $z_e$, that is, what the version looks like to someone without the secret. In *world 0* the note is unspent. There $K$ and $R$ are independent given $C$, and slot by slot the entries $`M_{e,i}`$ are drawn independently from $\nu_e$ with fresh randomness. So $K$, $M$ and $R$ are independent given $C$.

*World* $(e,i)$ runs the same process, but plants the version by setting $`M_{e,i}=v_e`$. Its density against world 0 is $`\mathbf{1}[M_{e,i}=v_e]/\nu_e(v_e)`$.

**The reader.** A *reader* is a fixed two-party protocol between the *key side*, with input $(C,K)$, and the *data side*, with input $(C,M,R)$. Its transcript is $\Pi'$. At the end the key side outputs a verdict, accept or reject, and $\Pi$ is $\Pi'$ together with the verdict.

We measure the traffic by entropy. The numbers $a$ and $b>0$ satisfy $H(\Pi'\mid C,M,R)\le a$ and $H(\Pi'\mid C,K)\le b$ in world 0. This holds if the transcript so far fixes who speaks next and at what length, and the key side sends at most $a$ bits in all and the data side at most $b$. One side's input and the other side's bits then determine $\Pi'$.

**Errors.** An honest spend fails with probability at most $\varepsilon$: world 0 accepts with probability $p_0\ge 1-\varepsilon$. A double spend passes with probability at most $\eta$, on average. More exactly, world $(e,i)$ accepts with probability $`\eta_{e,i}`$, the mean over $i$ is $\eta_e$, and the mean over $(e,i)$ is at most $\eta$.

**Healing.** The game *heals* (statistically) if in world 0 the versions of each family are independent given $(C,M)$. To allow for imperfect healing, we let $\mathrm{TC}$ bound the total correlation of each family's versions given $(C,M)$.

### From a ledger to the game

Slots are epochs. A scheme has *healing time* $h$ if versions at least $h$ epochs apart heal. A note of age at least $hT$ then gives $m=h$ families, the residue classes modulo $h$. If the scheme heals only $D$ failed attempts, take $T\le D+1$ and any $m\ge h$ with $mT$ at most the age.

In the separable case any set of epochs may serve as slots, with the entries of the other epochs put in $R$. So for a note of age $t$ we may also round up, taking $T=\lceil t/h\rceil$ and only the $m=t-h(T-1)$ longer residue classes.

An entry is what a spend publishes, with two kinds of data removed. One is its proof, signatures, signature keys, value commitments and ciphertexts. The other is whatever anyone can recompute from the chain, such as anchors. The context $C$ holds the schedule, the block salts (treated as fresh randomness) and the note's own commitment. All other note commitments are in $R$.

The data side is everything that is kept by the ledger, by archives and by *builders*, who turn the chain into the indexes that spends consult. The key side is the wallet program in the state it had before slot 1, together with every server, aggregator and consensus check that acts for its spend. A proof enters only as the verdict that its witness satisfies the relation. Bits are counted over the note's whole life, so caching and on-chain checkpoints spread the cost without lowering it.

A ledger fits the game under five hypotheses.

- *Public builder.* The data side has no secret that is correlated with $K$ given $C$. It reads no proof, signature, signature key, value commitment or ciphertext. Two ciphertexts to one payee are not independent for unbounded tests, so a builder that uses them is outside statistical healing.
- *Class size.* The ledger admits $n$ entries per slot that look like $v_e$. They form the note's *class*. If a spend hides the age of its note, $n$ is the whole load of an epoch.
- *Same note.* The note is not replaced by a spend to self.
- *One shot.* Mining $v_e$ alone spends the note. Section 8 treats spends of several messages.
- *Small double-spend error.* In world $(e,i)$, a wallet that has been restored to an old state tries a second spend. So $\eta$ is bounded by the double-spend error of the ledger.

### Real chains and seeded wallets

The game idealizes a ledger in three ways. Its other entries are mere samples, where real ones spend real notes. It asks for a whole family of versions to be independent, where the usual healing game tests one retry at a time. And it asks for statistical independence, where a real wallet derives all its versions from one short seed. The next lemma takes the three in turn.

**Lemma 2 (real chains, joint healing and seeds).**

- (a) Let the *real* worlds be as above, except that each $`M_{e',i'}`$ that is not planted spends one of the notes committed in $R$. Suppose that, for each world, the real and game distributions of $(C,K,M,R)$ are $\delta'$-close for a class of tests that contains the whole protocol. Then the errors $\varepsilon,\eta$ of the game exceed the real errors by at most $\delta'$. Worst-case bounds on the number of bits sent are unchanged.
- (b) In a separable family, let $u_e$ be independent samples that tests can draw given $C$. If $`(C,v_1,\ldots,v_{e-1},v_e)`$ and $`(C,v_1,\ldots,v_{e-1},u_e)`$ are $\delta_0$-close for each $e$, then $(C,v_1,\ldots,v_T)$ and $(C,u_1,\ldots,u_T)$ are $T\delta_0$-close.
- (c) Let a world be run from $n_s$ independent uniform seeds, each used only as the key of calls to a keyed function $\mathsf{F}$. Let its *ideal form* answer the calls under each seed by an independent uniform function, the note's function being part of $K$. Then the acceptance probabilities of the two forms differ by at most $`n_s\,\mathrm{Adv}`$, where $\mathrm{Adv}$ bounds the PRF advantage against $\mathsf{F}$ of tests that run the whole world. Bounds on the number of bits sent are unchanged.

*Proof.* (a) The verdict is a test.

(b) Neighboring hybrids $`(C,v_1,\ldots,v_e,u_{e+1},\ldots,u_T)`$ differ by at most $\delta_0$, since a test can draw $`u_{e+1},\ldots,u_T`$ itself.

(c) Replace the seeds one at a time. Two neighboring hybrids are one test with an oracle. It samples the other seeds and, lazily, the other functions, and outputs the verdict. ∎

The real worlds of (a) are valid chains: in world $(e,i)$ our note is spent, and one other note stays unspent. The term $\delta'$ is the spend unlinkability of all the other owners together, and is 0 when commitments and PRFs are ideal. Suppose that tests can draw from $\nu_e$, and replace the entries one at a time. Then $\delta'$ is at most $N$ times the advantage in telling one real spend from such a draw, for tests that run the rest of the world and may ask for the same owner's other spends.

In (b), the step $e=1$ is spend unlinkability, and the later steps are the usual healing game. This part supplies the joint distance that Section 4 uses. Closeness for efficient tests does not give statistical healing, so (b) alone does not bring a scheme under Theorem 1.

Part (c) is how the statistical theorems reach a seeded wallet, whose real versions have a large total correlation. They apply to the ideal form provided that it heals, as it does if the versions are outputs at distinct points. The errors become $\varepsilon+n_s\mathrm{Adv}$ and $\eta+n_s\mathrm{Adv}$, with $n_s$ about the number of entries, and figures at small $\varepsilon$ are to be read with these sums. Section 9 evaluates them.

An output that is used only as a further key is a seed of the ideal form, so (c) applies to it in turn. But (c) does not cover a seed that is sent to the data side, or placed in a note commitment other than through calls to $\mathsf{F}$. Section 4 covers both for a random oracle.

## 3. Lookups

### Any reader

The key side holds a few values, the data side holds very many, and they must decide whether any value is shared. In communication complexity this is *lopsided set disjointness*, studied by [Miltersen, Nisan, Safra and Wigderson](https://doi.org/10.1145/225058.225093) (1995), [Andoni, Indyk and Pătraşcu](https://doi.org/10.1109/focs.2006.56) (2006), and [Pătraşcu](https://doi.org/10.1137/09075336x) (2011). Theorem 1 is an average-case form of the bound for its blocked variant.

The proof looks at one entry and one version. To accept safely, the reader must have learned that they differ. So the transcript must all but rule out some set $Z$ of values for the entry, and place the version inside $Z$. The data side's $b$ bits are spread over $N$ entries, and $b/N$ bits can rule out only a set of probability about $b/N$. To place the version in so small a set, the key side must reveal about $\log(N/b)$ bits of it.

The parameter $\tau$ is the threshold for "all but ruled out". When both errors are negligible it can be tiny too, so that $\rho\approx 1$ and $c\approx 1.44$ below.

**Theorem 1 (the lookup bound).** Let $`0<\tau<1`$, $`c=c_{\tau}`$ and $\rho=1-\varepsilon-\eta/\tau>0$. Then every reader has

```math
a+1+\mathrm{TC}\ge T\big(\rho\log(c\rho N/b)-1\big).
```

If $\rho\ge 1/2$, the last 1 may be replaced by $H_2(\rho)$.

*Proof.* If $c\rho N/b\le 1$ the right side is at most 0, so assume the opposite. All distributions are those of world 0 unless marked. Fix $(e,i)$, and write $z=z_e$ and $\nu=\nu_e$.

*What a transcript reveals.* As in any two-party protocol, the event $\Pi=\pi$ is the intersection of an event on $(C,K)$ and an event on $(C,M,R)$. So $K$ and $(M,R)$ stay independent given $(\pi,z)$. Let $f$ and $g$ be the densities, with respect to $\nu$, of $v_e$ and of $`M_{e,i}`$ given $(\pi,z)$. Then $\alpha=\mathrm{KL}(f\nu\Vert\nu)$ measures what the transcript reveals about the version, and $\beta=\mathrm{KL}(g\nu\Vert\nu)$ what it reveals about the entry. Put $F=f\nu$ and $\langle f,g\rangle=\sum_yf(y)g(y)\nu(y)$. By independence and the density of world $(e,i)$,

```math
\Pr{}_{(e,i)}[\pi,z]=\Pr{}_0[\pi,z]\sum_y\frac{f(y)\nu(y)\,g(y)\nu(y)}{\nu(y)}=\Pr{}_0[\pi,z]\,\langle f,g\rangle.
```

So if double spends are rare, $\langle f,g\rangle$ must be small on most accepting transcripts.

*The key side's budget.* By Lemma 1(c), $\mathrm{E}\alpha=I(v_e;\Pi\mid z_e)\le I(v_e;\Pi\mid C,M,R)$. Given $(C,M)$, the versions are functions of $K$ and are independent of $R$. So by Lemma 1(d) the sum over a family is at most $H(\Pi\mid C,M,R)+\mathrm{TC}\le a+1+\mathrm{TC}$, where the 1 pays for the verdict. The mean of $\mathrm{E}\alpha$ over all slots is therefore at most $(a+1+\mathrm{TC})/T$.

*The data side's budget.* Likewise $`\mathrm{E}\beta=I(M_{e,i};\Pi\mid z_e)`$. By Lemma 1(d), the chain rule and Lemma 1(c),

```math
\sum_{e,i}\mathrm{E}\beta\le\sum_eI(M_e;\Pi\mid z_e)=I(M;\Pi\mid C)\le H(\Pi\mid C,K)\le b.
```

*One transcript.* Let $`Z=\{y:g(y)<\tau\}`$ be the set that is ruled out for the entry. It is small, since Lemma 1(a) gives $`\beta\ge c\,\nu(Z)`$. The version is likely to lie in it, since $\langle f,g\rangle\ge\tau(1-F(Z))$. More exactly $F(Z)\ge w$, where $w=\max(0,1-\langle f,g\rangle/\tau)$ if $\pi$ accepts and $w=0$ otherwise. Data processing and Lemma 1(b) now give

```math
\alpha\ge F(Z)\log\frac{1}{\nu(Z)}-H_2(F(Z))\ge w\log\frac{c}{\beta}-H_2(F(Z)).
```

Here $w>0$ forces $\nu(Z)>0$ and $\beta>0$, and the first term is read as 0 when $w=0$.

*Averaging.* Take expectations over $(\pi,z)$ and a uniform $(e,i)$, and write bars for the means. The formula for $`\Pr_{(e,i)}`$ gives $\bar{w}\ge p_0-\eta/\tau\ge\rho$. Since $w\le 1$, we have $w\log(c/\beta)\ge w\log c+w\log(w/\beta)$. So the log-sum inequality gives

```math
\mathrm{E}[w\log(c/\beta)]\ge\bar{w}\log(c\bar{w}/\bar{\beta})\ge\bar{w}\log(c\bar{w}N/b)\ge\rho\log(c\rho N/b).
```

The last step holds because $x\mapsto x\log(xA)$ increases where $xA\ge 1$. Finally, $\mathrm{E}H_2(F(Z))\le 1$. If $\rho\ge 1/2$ it is at most $H_2(\mathrm{E}F(Z))\le H_2(\rho)$, by concavity and $\mathrm{E}F(Z)\ge\rho$. Compare this lower bound on $\bar{\alpha}$ with the key side's budget. ∎

To turn bits into reads, count each read as an address sent and a cell received.

**Corollary 1 (reads, batches and single slots).** Parts (a) and (b) assume healing.

- (a) *Memory reads.* Suppose that the key side downloads a table of $P$ bits that does not depend on the note, and makes $t$ adaptive reads of $\omega_c$-bit cells in a memory of $2^{\sigma}$ cells. Then $t\sigma+1\ge T(\rho\log(c\rho N/(t\omega_c+P))-1)$.
- (b) *Batches.* Suppose that one key side acts for $u$ notes that are independent given $C$, whose versions have the same distributions $\nu_e$, and that each note's verdict has errors $\varepsilon,\eta$. Then the totals $a,b$ satisfy $a+u\ge uT(\rho\log(c\rho N/b)-1)$.
- (c) *One slot.* With or without healing, $I(v_e;\Pi\mid C,M,R)\ge\rho_e\log(c\rho_en/b)-1$, provided that $\rho_e=1-\varepsilon-\eta_e/\tau>0$.

*Proof.* (a) Take $a=t\sigma$ and $b=t\omega_c+P$.

(b) Append all $u$ verdicts to the transcript. Use worlds $(k,e,i)$ that plant version $e$ of note $k$, with $w$ defined from verdict $k$. The $uT$ versions of a family are independent, so $\bar{\alpha}\le(a+u)/(uT)$. The bound on $\bar{\beta}$ is unchanged.

(c) Average over $i$ only, using $\sum_i\mathrm{E}\beta\le b$. ∎

Take the year-old note at 100 transactions per second, with $T=51$ and $N=6.3\cdot 10^9$. With 25 reads of 96 bytes, the bound asks for 17.8 bits per version, or 910 in all. But 25 addresses of 35 bits carry only 875, so it takes at least 26 reads. The bound is about half of 51 because one address has room for about two versions' worth of bits.

At equal reads per note, a batch of $u$ notes multiplies $b$ by $u$, and so lowers the bound by $\rho\log u$ bits per version. For $\rho\approx 1$ the bound is vacuous once $b\approx cN/2$. This loss is real: a helper for $u=n$ notes can read all entries once, and the rest of its work is on the key side, where it is not counted. A service that takes its notes one at a time gains nothing of the kind, if its memory does not depend on the note at hand. Part (a) then applies to each note, with the other notes in $R$ and that memory on the data side.

### Labels, unlinked queries and state

Theorem 1 hardly changes as $\varepsilon$ goes to 0. Yet a filter that stores short fingerprints of the entries needs about $\log(1/\varepsilon)$ bits of each, to keep false matches down to $\varepsilon$. That factor returns if the transcript reveals little about each version in the worst case, and not just on average. Roughly, if the data side can never narrow a version down by more than $\lambda_e$ bits, it must send a filter of the $n2^{-\lambda_e}$ entries that remain.

This covers three natural kinds of reader. The first just sends *labels*, fixed fingerprints that a version would reveal and under which an index would record it. The second keeps its queries unlinkable to the dropped versions. The third asks nothing, and consults a state that validators keep.

**Theorem 2 (queries of bounded leakage).** Let $`\eta_e\le\eta<1-\varepsilon`$ for all $e$, and put

```math
d_0=d(\eta\Vert 1-\varepsilon)\ge(1-\eta)\log(1/\varepsilon)-H_2(\eta).
```

Let $f$ be the density, with respect to $\nu_e$, of $v_e$ given $(\Pi'=\pi',z_e)$ in world 0. If $f\le 2^{\lambda_e}$ for every $(\pi',z_e)$ of positive probability, then $`b\ge n\,d_0\sum_e2^{-\lambda_e}`$. The following also hold, and only (a) assumes healing.

- (a) *Non-adaptive labels.* Let the key side send only labels $r_1,\ldots,r_k$, of total length $a$. They are non-empty strings, functions of $(C,K)$, and independent and uniform given $C$. Let $(v_e,z_e)$ determine the labels in a fixed set $A(e)$, and let the other labels be jointly independent of $v_e$ given $z_e$. Under healing, $a\ge T\log(Nd_0/b)$.
- (b) *Unlinked queries.* For every $e$, let the distribution of $(\Pi',z_e,v_e)$ in world 0 be within total variation $\delta$ of that of $(\Pi',z_e,y)$, where $y$ is drawn afresh from $\nu_e$. If $`\eta<1-\varepsilon-\delta`$, then $`b\ge N\,d(\eta\Vert 1-\varepsilon-\delta)`$.
- (c) *State.* If the verdict depends on $(M,R)$ only through a state of $S$ bits, then $S\ge Nd_0$.

*Proof.* Fix $(e,i)$, and write $z=z_e$ and $\nu=\nu_e$. Let $g$ be the density of $`M_{e,i}`$ given $(\pi',z)$, and $\beta=\mathrm{KL}(g\nu\Vert\nu)$. Let $P_0$ and $P_1$ be the distributions of $(\Pi',z,K)$ in worlds 0 and $(e,i)$. In world 0, $K$ is independent of $`M_{e,i}`$ given $(\pi',z)$, so the density of $P_1$ against $P_0$ is $g(v_e)$. By Lemma 1(a),

```math
\mathrm{KL}(P_1\Vert P_0)=\mathrm{E}\sum_yf(y)\nu(y)\frac{\varphi(g(y))}{\ln 2}\le 2^{\lambda_e}\,\mathrm{E}\beta.
```

The verdict is a function of $(\Pi',z,K)$, so the left side is at least $`d(\eta_{e,i}\Vert p_0)`$. By Lemma 1(b), the mean of that over $i$ is at least $d(\eta_e\Vert p_0)\ge d_0$. As in Theorem 1, $`\sum_{e,i}\mathrm{E}\beta\le b`$, and the first claim follows.

(a) Given $(z,r)$ the answers are independent of $K$. So $f(y)=\Pr[r\mid v_e=y,z]/\Pr[r\mid z]\le 2^{\lambda_e}$, where $\lambda_e$ is the total length of the labels in $A(e)$. Two versions of a family cannot share a label: given $(C,M)$ it would be a non-constant function of each, contradicting their independence. So the sets $A(e)$ of a family are disjoint, and the mean of $\lambda_e$ is at most $a/T$. Convexity of $2^{-x}$ gives $b\ge Nd_02^{-a/T}$.

(b) Now $f$ may be large on rare transcripts, so we cap it at 1. Let $\chi(\pi',z,y)$ be the probability of acceptance in world 0 given $(\pi',z)$ and $v_e=y$, and 0 where $f(y)=0$. Let $Q_0$ and $Q_1$ draw $(\pi',z)$ as in world 0, and then draw $y$ from $\nu$ and from $g\nu$ respectively. Thus $\mathrm{KL}(Q_1\Vert Q_0)=\mathrm{E}\beta$.

Consider the test that accepts with probability $\chi\min(f,1)$. Under $Q_0$ it accepts with probability $y_e\ge\mathrm{E}\sum\nu f\chi-\mathrm{E}\sum\nu(f-1)^{+}\ge p_0-\delta$, which does not depend on $i$. Under $Q_1$ it accepts with probability $`x_{e,i}\le\mathrm{E}\sum\nu fg\chi=\eta_{e,i}`$, by the density of $P_1$. So $`\mathrm{E}\beta\ge d(x_{e,i}\Vert y_e)`$, and by Lemma 1(b) the mean over $i$ is at least $d(\eta\Vert 1-\varepsilon-\delta)$. Sum over $(e,i)$.

(c) Let the data side send the state. Then $\Pi'$ is a function of $(C,M,R)$, and (b) applies with $\delta=0$ and $b=S$. ∎

Part (c) is the classical filter bound of [Carter et al.](https://doi.org/10.1145/800133.804332), and $S$ counts memory and disk alike. Part (b) says that to heal the queries too, statistically, a spend must download as much as a filter of the whole class with error rate about $\varepsilon+\delta$. Even at $\varepsilon+\delta=1/2$, that is 7.7 MB per epoch of age at 100 transactions per second, against about 35 kB for 252 epochs of routed nullifiers. Private information retrieval that hides the query only computationally, or splits it among servers that do not collude, is outside (b).

### Schemes that nearly match

The bounds are nearly met by very simple schemes. Each keeps one version for a run of slots, called a *tile*, and then draws a new one. The reader checks the tiles one at a time.

In the *label scheme* the key side sends a prefix of its version. The data side answers with a bitmap of the suffixes that occur under that prefix, and the key side checks that its own suffix is absent. The suffixes have to be long, since a chance match makes an honest spend fail.

The *adaptive scheme* reads the suffixes a little at a time. The data side shows only the next short block of each entry under the prefix. Usually the version's own block is absent, and the tile is done. If it is present, a *hit*, the key side asks for the next block.

In the *filter scheme* the data side sends a bitmap of all prefixes that occur. The key side reveals its version only if its prefix is among them, in order to ask whether the match is real.

**Proposition 3 (matching schemes).** Take any $m$. Let a tile be a run of $m$ consecutive slots, with $n'=nm$ entries. Let the version be constant on each of the $T$ tiles, and uniform and independent across tiles. This is a separable game that heals, whose families are the residue classes modulo $m$. Let $2^{\ell}\ge 1$ and $2^s\ge 2$ be integers; $\ell$ and $s$ need not be, and an "$`\ell`$-bit string" is a symbol from a set of size $2^{\ell}$. Write $\mathrm{e}=2.718\ldots$ Each reader below has $\eta=0$, and $a,b$ are entropies as in Section 2.

- (a) *Labels.* If $`\varepsilon:=Tn'2^{-\ell-s}<1`$, there is a reader with error at most $\varepsilon$, $b=N2^{-\ell}\log(\mathrm{e}T/\varepsilon)$ and $a=T\log(N\log(\mathrm{e}T/\varepsilon)/b)$.
- (b) *Adaptive.* Let $B$ be binomial with parameters $(n',2^{-\ell})$, and put $p_B=1-(1-2^{-s})^B$ and $x=\mathrm{E}[H_2(p_B)/(1-p_B)]$. For each integer $j_0\ge 1$ there is a reader with error at most $`T\,\mathrm{E}[p_B^{j_0}]`$, $a=T(\ell+x)$ and $b=T(H(B)+2^sx)$. So, whatever the error, $a/T=\log(N/b)+g_0$ with $g_0=x+\log((H(B)+2^sx)/\mathrm{E}B)$.
- (c) *Filter with confirmation.* If $`\gamma:=n'2^{-s}<1`$, there is a reader with error at most $T\gamma 2^{-\ell}$ and $b=N\log(\mathrm{e}/\gamma)+T$, which has $\delta\le 2\gamma$ in Theorem 2(b).

*Proof.* In each scheme a planted version passes every test for presence, so the reader rejects and $\eta=0$. For the bitmaps we use $H_2(p)\le p\log(\mathrm{e}/p)$, whose right side increases on $(0,1]$.

(a) Versions have an $\ell$-bit prefix and an $s$-bit suffix, so $a=T\ell$. The reader accepts if no version is present. Each of the $2^s$ bits of a bitmap is set with probability at most $\bar{p}=n'2^{-\ell-s}=\varepsilon/T$. So we may take $b=T2^s\bar{p}\log(\mathrm{e}/\bar{p})=N2^{-\ell}\log(\mathrm{e}T/\varepsilon)$.

(b) Versions have an $\ell$-bit prefix and $j_0$ blocks of $s$ bits. For each tile the key side sends its prefix, which $B$ entries share. In round $j\le j_0$ it receives the bitmap of their $j$-th blocks, and sends one bit that says whether its own $j$-th block is a hit. It leaves the tile at the first miss, and rejects after $j_0$ hits.

Given $B$, the bitmaps are independent and each bit is set with probability $p_B$. Round $j$ is reached with probability $p_B^{j-1}$, independently of bitmap $j$. The error follows.

Given the entries, the prefix and the earlier hits, the bit sent in round $j$ has entropy $H_2(q_j)$, where $q_j$ is the fraction of set bits in bitmap $j$. By concavity $\mathrm{E}[H_2(q_j)\mid B]\le H_2(p_B)$. In the other direction, given $K$ and $B$, bitmap $j$ has entropy at most $2^sH_2(p_B)$ and fixes the bit sent. Sum the two geometric series, and add $\ell$ to the first and $H(B)$ to the second. Finally, $`N/T=2^{\ell}\,\mathrm{E}B`$.

(c) Versions have $s+\ell$ bits. For each tile the data side sends the bitmap of $s$-bit prefixes, of entropy at most $2^s\gamma\log(\mathrm{e}/\gamma)=n'\log(\mathrm{e}/\gamma)$. Only on a hit does the key side send its version and receive one bit. To bound $\delta$, let $\Pi'(y)$ be the transcript with $y$ in place of $v_e$. Jointly with $z_e$, the pair $(\Pi'(v_e),y)$ has the distribution of $(\Pi'(y),v_e)$, and $\Pi'(y)=\Pi'(v_e)$ unless $y$ or $v_e$ hits. ∎

We compare these with the bounds, leaving the verdict bit aside. For small $\varepsilon$, the adaptive scheme sends $g_0+0.47$ bits per version more than Theorem 1 requires. With $\mathrm{E}B\approx 0.11\cdot 2^s$ and $s=16$ we compute $g_0=2.83$, so the gap is 3.3 bits.

The label scheme is only $\log(\log(\mathrm{e}T/\varepsilon)/\log(1/\varepsilon))$ bits per version above Theorem 2(a). Both it and that bound carry about $\log\log(1/\varepsilon)$ bits per version that the adaptive scheme does without, so this term is the price of non-adaptivity. For large $\ell$, the filter scheme is at most about $\log(2\mathrm{e})$ bits per entry above Theorem 2(b).

These schemes test the bounds, and would need more to serve a ledger. They do not authenticate their answers, and their analysis is for honest entries, not for entries chosen by grinding. The adaptive scheme's longest answer is $j_0$ bitmaps per tile, so it does not show that a reader with messages of fixed length can come as close.

### One message to a helper

Suppose that the wallet makes no lookups, and sends a single string to a helper who holds the whole chain. That string still has to grow linearly with $T$.

**Theorem 4 (key material).** Assume healing, $n\ge 64$ and $`\eta<1-\varepsilon`$. Let the verdict be any function of $(C,A,M,R)$, where $A$ is a function of $(C,K)$ with $a$ bits. Then

```math
a\ge T\max\big(d(\eta\Vert 1-\varepsilon),\ (15/16-\varepsilon-\eta)(\log n-6)-1\big).
```

For small errors the first term is about $\log(1/\varepsilon)$ bits per version. The second is of order $\log n$, and needs only small constant errors.

*Proof.* Let $f$ be the density of $v_e$ given $(A,z_e)$, and put $F=f\nu$ and $\alpha=\mathrm{KL}(F\Vert\nu)$. Let $e$ range over the family in which the mean of $\eta_e$ is least, and so at most $\eta$. By Lemma 1(c, d), $\sum_e\mathrm{E}\alpha\le\sum_eI(v_e;A\mid C,M)\le a$. We bound $\mathrm{E}\alpha$ from below in two ways.

*First term.* Consider the test on $(A,z,y)$ that sets $`M_{e,i}=y`$ for a uniform $i$, draws the rest of $(M,R)$ and outputs the verdict. With $y=v_e$ it accepts with probability $\eta_e$. With $y$ drawn from $\nu$ it runs world 0. So $\mathrm{E}\alpha\ge d(\eta_e\Vert p_0)$. Average over $e$, using Lemma 1(b).

*Second term.* The helper can notice one planted entry among $n$ only if $A$ makes the version about $n$ times likelier than it was. Given $(A,z)$, and with $i$ uniform, the density of $(M,R)$ against world 0 is $`\frac{1}{n}\sum_if(M_{e,i})`$. Let $`G=\{f>n/64\}`$, and split the density as $L_1+L_2$, the terms inside and outside $G$. Then $\mathrm{E}L_1=F(G)$, $\mathrm{E}L_2\le 1$ and $`\mathrm{Var}\,L_2\le\frac{1}{n}\cdot\frac{n}{64}\mathrm{E}_{\nu}f=\frac{1}{64}`$. So the distance from world 0 is

```math
\mathrm{TV}=\mathrm{E}(L_1+L_2-1)^{+}\le F(G)+\frac{1}{2}\mathrm{E}|L_2-\mathrm{E}L_2|\le F(G)+\frac{1}{16}.
```

The verdict shows that $`\mathrm{E}\,\mathrm{TV}\ge 1-\varepsilon-\eta_e`$. Markov's inequality gives $\nu(G)\le 64/n$, so $\alpha\ge F(G)\log(n/64)-1$. Average over $e$. ∎

The theorem holds for each note of a batch that sends its own string, with the other notes in $R$. An adaptive reader avoids the first term, by Proposition 3(b). And the statement is statistical, so a wallet avoids it altogether by handing the helper a 32-byte seed. Theorem 5(b) is the form that survives seeds: for a random oracle, it counts the helper's hash calls along with the string.

## 4. Seeds, random oracles and key agreement

A real wallet's versions come from one seed, and only look independent. Lemma 2(c) covers a seed that is kept as a PRF key, but a scheme might also hash it into the note commitment, or hand it to a server. Could a reader profit from a relation among the versions that no efficient test can see?

### With a random oracle

If the relation is made with a random oracle alone, it lives at the few points that the wallet queried. Someone who sees the versions can query every point that the wallet is at all likely to have asked, and healing says that even this observer cannot tell the versions from independent ones. The builder, who lacks the secret, is unlikely to hit the remaining points. So to the builder the versions might as well be independent, and Theorem 1 applies with larger errors.

**The oracle game.** All parties are classical, and share a uniform function $O$ from $\iota$-bit to $\omega$-bit strings. There is one separable family. The entries of other epochs count as part of the builder's own sampling, so $N=nT$. A public algorithm $\mathsf{Samp}^O(C,e)$ samples the entry that an unrelated note would publish in slot $e$.

- The *wallet run* has a view $W$, made of its randomness, its queries $Q_W$ and their answers. It outputs $\mu=(C,v_1,\ldots,v_T)$ and a state $\sigma(W)$ of $\kappa$ bits, such as a seed.
- The *ideal run* has a view $W^{\circ}$. It makes $C$ by a wallet run, samples $u_e\gets\mathsf{Samp}^O(C,e)$ with fresh randomness, and outputs $\mu=(C,u_1,\ldots,u_T)$. Each of the two runs makes at most $q_1$ queries.
- The builder draws $R$ and all $`M_{e,i}\gets\mathsf{Samp}^O(C,e)`$, and in world $(e,i)$ overwrites $`M_{e,i}`$ by $v_e$. It then computes the data $\mathcal{D}$ from $(C,M,R)$. It makes at most $q_B$ queries in all.
- The reader runs on $(C,\sigma(W))$ and fresh randomness, with access to $\mathcal{D}$. It makes at most $q_R$ queries and has errors $\varepsilon,\eta$.

Healing now means that the outputs $\mu$ of the two runs are $\delta(Q)$-close for tests with unlimited computation and $Q$ classical queries. This is the joint distance. By Lemma 2(b) it is at most $T\delta_0$, with $\delta_0$ taken at $Q+q_1$ queries so that the test can draw the samples $u_e$.

**Theorem 5 (the lookup bound with a random oracle).** Fix $`0<\tau<1`$, a threshold $t>0$ and an integer $r\ge 1$. Put

```math
Q=4r\lceil q_1/t\rceil,\qquad\xi=(2q_B+q_R)t+2^{1-r}+2\delta(Q),
```

and let $\rho=1-\varepsilon-\xi-(\eta+\xi)/\tau>0$.

- (a) *Reads.* Suppose that the reader sends at most $a$ bits to the holder of $\mathcal{D}$ and receives at most $b$, and that the holder makes no query once $\mathcal{D}$ is built. Then $`a+1\ge T(\rho\log(c_{\tau}\rho N/b)-1)`$.
- (b) *Hash calls.* If the reader has free access to all of $\mathcal{D}$, then $`\kappa+q_R\omega+1\ge T(\rho\log(c_{\tau}\rho N/(q_R\iota+1))-1)`$.

So handing a server the seed moves the cost without removing it. A server that hashes the seed is part of the reader, and then its own reads count in (a) and its hash calls in (b). Part (b) is mild. It asks for calls only once the $\kappa$ bits of state are used up, and then for fewer than $(\log N)/\omega$ per version.

*Proof.* *The learner.* The observer is a learner of heavy queries, after [Barak and Mahmoody](https://eprint.iacr.org/2008/032), who sharpen the attack of [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012) on key agreement from a random oracle. On input $\mu$ it starts with an empty table $L$ of oracle values. A point $x$ outside $L$ is *heavy of the first kind* if $\Pr[x\in Q_W\mid\mu,L]\ge t$ in the wallet run, and *of the second kind* if $`\Pr[x\in Q_{W^{\circ}}\mid\mu,L]\ge t`$ in the ideal run. If $(\mu,L)$ is impossible in a run, no point is heavy of that kind. While a heavy point exists, the learner queries the first one and adds it to $L$. It also stops if it has made $Q$ queries, an event that we call Cap. Write $\delta=\delta(Q)$.

Cap is rare. It needs at least $Q/2$ queries of one kind. In the wallet run, given any intermediate $(\mu,L)$, each later query of the first kind is a new point that lies in $Q_W$ with probability at least $t$. So their expected number is at most $q_1/t$, and by Markov's inequality $2\lceil q_1/t\rceil$ more occur with probability at most $1/2$. Repeating this $r$ times, $Q/2$ of them occur with probability at most $2^{-r}$ in the wallet run, hence at most $2^{-r}+\delta$ in the ideal run. For the second kind, the same argument gives $2^{-r}$ in the ideal run directly. So Cap has probability at most $2^{1-r}+\delta$ there.

*Resampling the oracle.* Write $W\triangleright U$ for the oracle that answers from $W$ on $Q_W$ and from $U$ elsewhere. Given $(\mu,L)$, draw the following independently:

- an oracle $U$ that agrees with $L$ and is uniform elsewhere;
- a view $W'$ from the posterior of the wallet run, or a fixed view if $(\mu,L)$ is impossible there;
- a view $W^{\circ}$ from the posterior of the ideal run;
- the randomness of the builder and the reader.

In either run, the event that the view and the table take given values depends only on the run's randomness and on $O$ at the view's queries and at $L$. So given $(\mu,L)$ and the view, the oracle is distributed as that view $`\triangleright\,U`$.

*Four games.* Fix a world, and let $B$ be the event of a wrong verdict: reject in world 0, accept otherwise. In world $(e,i)$ the builder plants the $e$-th entry of $\mu$. The reader always uses the state $\sigma(W')$.

- $G_0$: $(\mu,L)$ comes from the wallet run, and builder and reader both use $W'\triangleright U$. This is the real game.
- $G_1$: the builder uses $U$. Its queries are now independent of $W'$. Without Cap, each lies in $`Q_{W'}\setminus L`$ with probability below $t$, and if none does, the games agree. So $\Pr_1[B,\text{no Cap}]\le\Pr_0[B]+q_Bt$.
- $G_2$: $(\mu,L)$ comes from the ideal run. The rest of the game is a randomized function of $(\mu,L)$ that needs no query, so this costs $\delta$.
- $G_3$: for both parties, $U$ is replaced by $O=W^{\circ}\triangleright U$. The run of $G_2$ is independent of $W^{\circ}$ given $(\mu,L)$, so without Cap this costs $(q_B+q_R)t$.

Adding the probability of Cap gives $\Pr_3[B]\le\Pr_0[B]+\xi$.

*Back to Theorem 1.* In $G_3$ the triple $(O,\mu,L)$ is distributed as in the ideal run, $L$ is a function of $(O,\mu)$, and $W'$ uses fresh randomness. Given $(O,C)$, the $u_e$ are independent, and the entries are independent with the same distributions. The reader's program is the same in all worlds. So $G_3$ is a healing game of Section 2, with context $(O,C)$, secret $(u,W')$, versions $u_e$ and errors $\varepsilon+\xi$ and $\eta+\xi$.

For (a), the key side runs the reader with the oracle $W'\triangleright O$. The holder of $\mathcal{D}$ makes no query in any game, so the counts above are complete, and Theorem 1 applies. For (b), the key side sends $\sigma(W')$ and the data side runs the reader. It sends each oracle query, padding their number to $q_R$, receives the answer of $W'\triangleright O$, and at the end sends the verdict. Apply Theorem 1 with $a=\kappa+q_R\omega$ and $b=q_R\iota+1$. ∎

Healing against quantum tests implies healing against classical ones, so the theorem also covers schemes meant for quantum attackers, as long as the honest parties query classically. It is a black-box result, in which proofs about the hash enter only as ideal verdicts. Versions that are tied together by public-key structure do not heal against unlimited computation, and lie outside it.

### Without an oracle

Without an oracle we can show something narrower: a reader that beats the bound with one short query yields key agreement. Alice publishes her versions and her query. Bob builds a chain, secretly chooses whether to plant one of her versions in it, and answers the query. Alice's verdict tells her what he chose. An eavesdropper who could tell reliably would do as well on independent versions, and would then be a reader that contradicts Theorem 1.

The difficulty is that independent versions come with no query. A lemma of Gentry and Wichs supplies one, at a cost exponential in its length, which is why the query has to be short.

**Lemma (auxiliary information; [Gentry and Wichs](https://eprint.iacr.org/2010/610), Lemma 3.1).** Let $X$ and $\bar{X}$ be $\gamma$-close for circuits of size $s$, and let $A$ be an $a$-bit string jointly distributed with $X$. Then there is a string $\bar{A}$, jointly distributed with $\bar{X}$, such that $(X,A)$ and $(\bar{X},\bar{A})$ are $2\gamma$-close for circuits of size $s\cdot\mathrm{poly}(\gamma/2^a)$.

**Theorem 6 (beating the bound gives key agreement).** Take the game of this section without an oracle. Let all algorithms run in polynomial time, let $\varepsilon,\eta$ be negligible, and let the outputs $\mu$ of the two runs be negligibly close for polynomial-size circuits. Let the reader send one query $A$ of $a=O(\log\lambda)$ bits and receive one answer of $b$ bits, a query of any other length being read as $0^a$. Let $`1/\mathrm{poly}\le\zeta<\tau<1`$ and $\rho_0=1-\zeta/\tau$. If, for all large $\lambda$,

```math
a+1<T\big(\rho_0\log(c_{\tau}\rho_0N/b)-1\big),
```

then key agreement exists. The tests and the eavesdropper are classical circuits, as in the lemma.

*Proof.* Alice does the wallet run and sends $(\mu,A)$. Bob draws a bit $x$, builds world 0 if $x=1$ and a uniform world $(e,i)$ if $x=0$, sends the answer and outputs $x$. Alice outputs 1 if she accepts. They disagree with probability at most $(\varepsilon+\eta)/2$. They run $k=\lceil\lambda/\zeta\rceil$ copies and take the exclusive-or of their outputs as the key, so disagreement stays negligible.

Fix a polynomial-size eavesdropper and a polynomial $p$. Since $2^a$ is polynomial, the lemma gives, for large $\lambda$, a string $\bar{A}$ such that $(\mu,A)$ and $(C,u,\bar{A})$ are $1/(pk)$-close for circuits that run Bob and the eavesdropper. Replace the copies one at a time, fixing the others as advice. This costs $1/p$.

In a replaced copy, let $q$ be the total variation distance between the transcripts for $x=0$ and $x=1$. The best test between them is the verdict of a reader with secret $(u,\bar{A})$ in a healing game of Section 2, and its errors satisfy $\varepsilon'+\eta'=1-q$. If $q>1-\zeta$, then $1-\varepsilon'-\eta'/\tau>\rho_0$. The hypothesis forces $`c_{\tau}\rho_0N/b>1`$, so the bound of Theorem 1 increases with $\rho$ from $\rho_0$ on, and this reader would violate it. Hence $q\le 1-\zeta$.

For a uniform bit we have $`\mathrm{E}\,|\mathrm{E}[(-1)^x\mid\text{transcript}]|=q`$, and this quantity multiplies over independent copies. So the eavesdropper guesses the key with probability at most $\frac{1}{2}+\frac{1}{2}\mathrm{e}^{-\lambda}+\frac{1}{p}$. ∎

The theorem is asymptotic. It covers a constant number of non-adaptive reads, and the adaptive case is open. It is meant for the nullifier scheme on its own, since a ledger's encrypted memos already contain key agreement. So it says which tools such a reader needs, and does not obstruct a design that is willing to use them in its entries.

## 5. Local builders: no assumption helps

Section 4 allowed any index and asked about the cryptography. Now we allow any cryptography and restrict the index. Think of a hash table, where an entry affects one bucket and anyone can compute which. If two dropped versions of a note tended to fall in the same bucket, an observer could link them. So they fall in different buckets, and a spend has to read them all, since it must notice if any one version was mined.

**Local builders.** A chain $\Gamma$, known to the adversary, determines an array of cells by a public rule. The builder is *local*, with parameters $m_c$ and $p$, if two things hold.

- Adding an entry $y$ in slot $e$ changes only the cells in an efficiently computable set $\mathrm{Inf}(\Gamma,e,y)$ of at most $m_c$ cells.
- Let $u_e$ be the entry of an unrelated note, independent of our note's secret given $\Gamma$. Given $\Gamma$, any one cell lies in the set of $u_e$ with probability at most $p$.

**The game.** Versions $v_1,\ldots,v_D$ of our note were handed out and dropped. World 0 has the chain $\Gamma$, and world $e$ adds $v_e$ to it in slot $e$. The wallet, which may remember its versions, hands out a further entry $`v^{*}`$, a function of its secret. The verdict on this spend is computed from the secret by reading cells adaptively, and depends on the world in no other way. World 0 rejects with probability at most $\varepsilon$, and each world $e$ accepts with probability at most $\eta$.

In world 0, at most $k_p$ *public* cells are read, whose addresses anyone can compute efficiently from $`(\Gamma,v^{*})`$, and at most $k$ other, *hidden* cells. Healing is needed only for pairs and for efficient tests: $`(\Gamma,v_e,v_{e'})`$ is $\delta$-close to $`(\Gamma,v_e,u_{e'})`$ for $e\ne e'$, and $`(\Gamma,v_e,v^{*})`$ is $\delta$-close to $`(\Gamma,u_e,v^{*})`$.

**Theorem 7 (one read per heal).** If $`k<D`$, then

```math
1-\varepsilon-D\eta\le\binom{D}{2}(m_cp+\delta)+D(k_pp+\delta).
```

The last term is absent if $k_p=0$.

*Proof.* Run all worlds on the same $\Gamma$, secret and randomness. With probability at least $1-\varepsilon-D\eta$, world 0 accepts and all the others reject. Then each $\mathrm{Inf}(\Gamma,e,v_e)$ meets the cells read in world 0, since otherwise world $e$ would run identically, by induction on the reads. A given set meets a public cell with probability at most $k_pp+\delta$, since this is an efficient test on $`(\Gamma,v_e,v^{*})`$. If none does, two of the $D>k$ sets share a hidden cell. But a given pair intersects with probability at most $m_cp+\delta$. ∎

Take the memory that Section 9 assumes at 100 transactions per second, with $2^{35}$ cells. A hash table that sends each entry to one uniform cell has $m_c=1$ and $p=2^{-35}$. With $D=51$, no public reads and negligible $\varepsilon,\eta,\delta$, the left side is about 1 and the right side about $4\cdot 10^{-8}$. So our year-old note takes all 51 reads here, against the 26 that Corollary 1(a) asks of any index in the same memory.

Cells that only authenticate and never change an honest verdict, such as tree roots, have $p=1$ and must be left out of the array. Sorted tables and solved linear systems are not local, since one new entry can change many cells.

## 6. Publishing more to read less

Besides keeping its versions apart, a wallet wants *forward privacy*: its lookups should not let a server recognize the entry that it publishes afterwards. Looking up a lifelong nullifier in the clear fails this outright. With one value for each of $E$ epochs, a spend publishes one value and looks up as many as $E-1$ old ones. In between, give the note a value for each interval of a binary tree over the epochs. A spend then publishes about $\log E$ values, for the intervals that contain its epoch, and looks up at most as many, for intervals that have closed.

Could a cleverer encoding make both numbers small? Count information in units of $\ell$ bits, roughly what a lookup must reveal about one version. Theorem 8 says that if forward privacy is statistical, the units published and the units sent add up to at least $\log E$, less a constant.

**The setting.** The epochs are $0,\ldots,E-1$, and $Z=(C,M,R)$ in world 0. Here $v_e$ is the entry of a first spend at epoch $e$. A *dormant* wallet does nothing until it spends. If it spends at epoch $j$, with $`1\le j<E`$, let $A_j$ be what it sends to the data of the epochs below $j$, together with its verdict. All the $A_j$ are functions of one $(K,Z)$, and we write $`A_{\le m}=(A_1,\ldots,A_m)`$. We assume the following, for numbers $a',\Lambda>0$ and $\ell_0>\psi\ge 0$.

- (i) *Short queries:* $H(A_j\mid Z)\le a'$.
- (ii) *Forward privacy:* $`I(v_e;A_{\le e}\mid Z)\le\psi`$.
- (iii) *Short entries:* $`I(v_e;A_{\le E-1}\mid Z)\le\Lambda`$, which holds if entries have $\Lambda$ bits.
- (iv) *Earlier versions are ruled out:* $I(v_e;A_j\mid Z)\ge\ell_0$ for $`e<j`$.

Given $Z$, the string $A_j$ determines the transcript. So if $\eta_e\le\eta$ for every pair $`e<j`$, Corollary 1(c) gives (iv) with $\ell_0=\rho\log(c\rho n/b)-1$, and (i) holds with $a'=a+1$. Condition (ii) protects $v_e$ against the queries of all dormant readers up to epoch $e$ taken together. For deterministic labels this is the usual notion, but for randomized readers it asks more than a game with one reader does.

**Theorem 8 (published bits).** Put $\ell=\ell_0-\psi$, $w_0=\Lambda/\ell$ and $r_0=a'/\ell$.

- (a) We have $\ln E\le w_0\ln(1+r_0/w_0)+r_0\ln(1+w_0/r_0)+1.43$, and so $w_0+r_0\ge\log(E/4.2)$.
- (b) *With $D$ heals.* Let $U_e$ be the $D+1$ versions at $e,e+h,\ldots,e+Dh$. Suppose that they are independent given $Z$, that each satisfies (iv), and that $`I(U_e;A_{\le e}\mid Z)\le(D+1)\psi`$. Suppose also that each version has a part of $\Lambda$ bits, such that $`A_{\le E-1}`$ is independent of $U_e$ given these parts and $Z$. Then (a) holds with $\lceil E/(Dh+1)\rceil$ for $E$ and $r_0/(D+1)$ for $r_0$.

*Proof.* (a) Condition on $Z$ throughout. For $`e<j`$, the version $v_e$ and the query $A_j$ share at least $\ell$ bits that the queries up to $e$ do not reveal. We charge each of these bits to the query $A_m$ that first reveals it.

Let $`J(m)=I(v_e;A_j\mid A_{\le m})`$. Then $`J(e)=I(v_e;A_j,A_{\le e})-I(v_e;A_{\le e})\ge\ell`$ and $J(j)=0$. For any $X,Y,V$, expanding $I(X;Y,V)$ and $I(Y;X,V)$ both ways gives $I(X;Y)-I(X;Y\mid V)\le\min(I(X;V),I(Y;V))$. So $J(m-1)-J(m)\le\min(x_e(m),y_j(m))$, where $`x_e(m)=I(v_e;A_m\mid A_{<m})`$ and $`y_j(m)=I(A_j;A_m\mid A_{<m})`$. Telescoping and the chain rule give

```math
\ell\le\sum_{e<m\le j}\min(x_e(m),y_j(m)),\qquad\sum_mx_e(m)\le\Lambda,\qquad\sum_{m\le j}y_j(m)\le a'.
```

Sum the first inequality over all pairs $(e,j)$, with weight $1/k$ for $k=j-e+1$. Fix $`0<p<1`$. For a term $m$, let $s=m-e$ and $s'=k-s=j-m+1$, both in $[1,k-1]$. Bound the minimum by $x_e(m)$ if $s\ge pk$. Otherwise $s'>(1-p)k$, and we bound it by $y_j(m)$.

For fixed $(e,m)$, the weights on $x_e(m)$ sum to at most $`\sum_{s<k\le s/p}1/k\le\ln(1/p)`$. For fixed $(j,m)$, those on $y_j(m)$ sum to at most $\ln(1/(1-p))$. So

```math
E\left(\Lambda\ln\frac{1}{p}+a'\ln\frac{1}{1-p}\right)\ge\ell\sum_{k=2}^E\frac{E-k+1}{k}=\ell\big((E+1)\mathcal{H}_E-2E\big)\ge\ell E(\ln E-1.43),
```

since the harmonic number satisfies $`\mathcal{H}_E\ge\ln E+0.577`$. Taking $p=w_0/(w_0+r_0)$ gives the first claim. Its two logarithmic terms add up to $(w_0+r_0)H_2(p)\ln 2$, and $`\mathrm{e}^{1.43}<4.2`$, which gives the second.

(b) Keep only the epochs that are multiples of $Dh+1$. For such $`e<j`$ all the versions in $U_e$ precede $j$, so Lemma 1(d) gives $I(U_e;A_j)\ge(D+1)\ell_0$. The information between $U_e$ and all the $A_m$ is at most the entropy of the parts, $(D+1)\Lambda$. Dropping readers only lowers the left sides of (ii) and (iii). Apply (a) to $U_e$. ∎

In (b), condition (iii) for each version alone would not be enough, since a query equal to the exclusive-or of two versions says nothing about either. And because the theorem is statistical, an entry that carries a seed is outside it.

For forward-private schemes that publish $w_0$ labels and look up $r_0$, chosen by the epoch alone, the exact limit is $\binom{w_0+r_0}{w_0}$ epochs, by Theorem 5(a) of [routed nullifiers](routed-nullifiers.md). Theorem 8 has the same shape and allows any encoding, but it is looser: at $(w_0,r_0)=(5,7)$ it gives about 14,500 epochs, against $\binom{12}{5}=792$.

A published string has a second reason to be long. A dropped version reveals a string that its note will have to publish if it is spent before it heals, and an attacker who gets the same string on chain first has blocked that spend.

**Proposition 9 (length of a published string).** Suppose that a spend publishes a $\kappa_f$-bit string, and that an equal string on chain blocks it. Suppose that anyone can publish the string of a dummy spend, drawn uniformly at one evaluation each. Let an attacker know $x$ distinct strings that unspent notes must still publish. After $q$ evaluations it holds a dummy with one of these strings with probability $1-(1-x2^{-\kappa_f})^q\ge 1-\mathrm{e}^{-qx/2^{\kappa_f}}$. If that dummy is mined first, it blocks the note, whatever salt is applied later.

*Proof.* Each draw hits with probability $x2^{-\kappa_f}$, and equal strings stay equal under any function. ∎

For a classical ratio of work to success of $2^{128}$ we need $\kappa_f\ge 128+\log x$, which is 20 bytes at $x=2^{30}$. The draws do not depend on the targets, so an attacker may store its $q$ dummies first and wait. Then $x$ counts every string that is exposed while a stored dummy can still be published, and not only those exposed at once.

For quantum search we use the usual estimate for Grover's algorithm, $(2^{\kappa_f}/x)^{1/2}$ queries. At the same $x$, that is $2^{113}$ for 32 bytes, and reaching $2^{128}$ takes $256+\log x$ bits, or 36 bytes. The estimate needs the targets before the search starts, and it leaves out the cost of testing, in superposition, for membership in their list. The proposition does not cover dummies that are not free, or strings that are only looked up.

## 7. The least time to heal, and paid aborts

How soon can a retry be unlinkable, if reads are no object? Suppose that a wallet hands out a spend at block 100, which can be mined up to block 140. It retries at block 150, with evidence that the note was unspent up to block 130. Had the first spend been mined in block 135, that evidence would still be good. So only the validators' public check of the retry's entry stands between the owner and a double spend.

But anyone who kept the dropped spend can insert it into a private copy of the chain and run that check. A conflict tells them that the two spend the same note. Here the first spend's *life* is 40 blocks and the retry's *evidence lag* is 20, so the retry has to wait until block 160. This observer is efficient, so as long as the check is public, no hardness assumption helps.

Theorem 10 shows this for an observer who also mines and owns all other notes. Such an observer can prove their later spends again on the copy, over at most one evidence lag of blocks. The argument carries over to an observer who only watches, on two conditions. The public checks read only the chain's entries, and the owners of the later spends could prove them again on the copy with the same entries. The observer then runs the public checks without those proofs, and the double spender in the argument plays those owners too.

A spend might instead begin with a message that does not spend the note, but pays a fee $y$ out of it. Stopping there is a *paid abort*. A later *complete* spend, one that does spend the note, must then pay out $y$ less, either by claiming a smaller value in its witness or through a public charge. The same private copy shows that a retry that heals, and whose evidence does not rule the first message out, gives up $y$ even if that message was dropped.

**The ledger.** A message is a pair $(v,\pi)$, where $v$ is its entry and $\pi$ holds the proof, the anchors and the signatures. A chain $\Gamma$ accepts it if it verifies, $\mathsf{Ver}(\Gamma,v,\pi)=1$, and passes the conflict test, $\mathsf{Tst}(\Gamma,v)=1$. The chain also deducts a charge $\mathsf{ch}(\Gamma,v)$. All three functions are public and efficient. The witness fixes the value $z$ that the message claims, and the payout is $z-\mathsf{ch}$. Except with probability $\eta$, no efficient party gets two complete spends of a note accepted, or gets more paid against a note than it is worth.

**The pair game.** The adversary mines, and owns all other notes. At height $t_0$ a wallet hands out a message $x$ for a note of value $V$. The adversary extends the chain, without $x$, to $\Gamma$ of height $t'\ge t_0$. It then receives a complete spend $(v',\pi')$, of the same note if $\beta=0$ and of an independent note of the same value and class if $\beta=1$. Healing means that its output probabilities in the two cases differ by at most $\delta$.

**The private copy.** For $`t_0<t_1\le t'+1`$, let $\Gamma^{+}$ be $\Gamma$ with $x$ inserted first in block $t_1$, after any public lift to a newer anchor, and with the adversary's own later messages proved again. Block salts are fresh randomness, the same in $\Gamma$ and $\Gamma^{+}$. We need two events.

- $\mathrm{In}$: the copy $\Gamma^{+}$ accepts $x$ and then the adversary's later messages, so that it is a valid chain. It has probability at least $s$.
- $\mathrm{Diff}$: the insertion makes a public difference to the later spend, $\mathsf{Tst}(\Gamma^{+},v')=0$ or $\mathsf{ch}(\Gamma^{+},v')\ne\mathsf{ch}(\Gamma,v')$. The rate of *false conflicts*, $\varepsilon_c$, bounds $\Pr[\mathrm{In},\mathrm{Diff}]$ for $\beta=1$.

The later spend is *blind to block* $t_1$ if it can still be proved on the copy. That is, for $\beta=0$ and on $\mathrm{In}$, an efficient algorithm with the note's secret outputs $\pi''$ with the same $z$ and $\mathsf{Ver}(\Gamma^{+},v',\pi'')=1$. Only the evidence that the note is unspent matters here, because $\pi''$ may use new signatures, and a new anchor for the note's inclusion. If $v'$ depends on a salt that is instead hashed from the contents of a block at or above $t_1$, blindness can fail, and then the theorem says nothing.

**Life and lag.** A complete spend handed out at $t_0$ has *life* $\mathrm{Life}\ge 1$ if $\Pr[\mathrm{In}]\ge s$ for all $t_1\le t_0+\mathrm{Life}$. A spend handed out at $t'$ has *evidence lag* $\mathrm{Lag}\ge 0$ if it is blind to all blocks above $t'-\mathrm{Lag}$. Both are counted in blocks, and may vary within an epoch.

**Theorem 10 (public conflicts link).**

- (a) *Linking.* If $x$ is a complete spend and the later spend is blind to $t_1$, then $\delta\ge s-\eta-\varepsilon_c$.
- (b) *Life and lag.* That bound holds whenever $`t'-t_0<\mathrm{Life}+\mathrm{Lag}`$, with the life of $x$ and the lag of the later spend.
- (c) *A heal costs the abort.* Suppose that accepting $x$ pays $y$ out of the ledger against the note, and that the later spend is blind to $t_1$. Then for $\beta=0$ we have $`\Pr[\mathrm{In},\ z-\mathsf{ch}(\Gamma,v')>V-y]\le\eta+\varepsilon_c+\delta`$, although $x$ was never mined. So the later spend pays out more than $V-y$ with probability at most $1-s+\eta+\varepsilon_c+\delta$.

*Proof.* The adversary builds $\Gamma^{+}$ privately, and outputs 1 on $\mathrm{In}$ and $\mathrm{Diff}$. So by healing, $\Pr[\mathrm{In},\mathrm{Diff}]\le\varepsilon_c+\delta$ for $\beta=0$. On $\mathrm{In}$ without $\mathrm{Diff}$, the copy accepts $x$ and then $(v',\pi'')$, with payout $z-\mathsf{ch}(\Gamma,v')$. A party that plays both owner and miner can run the whole game privately and publish $\Gamma^{+}$.

In (a) this is a double spend, so $s-\varepsilon_c-\delta\le\eta$. In (c), the stated event without $\mathrm{Diff}$ pays more than $V$. For (b), take $t_1=\max(t_0,t'-\mathrm{Lag})+1$. Then $`t_0<t_1\le t'+1`$, $t_1>t'-\mathrm{Lag}$ and $t_1\le t_0+\mathrm{Life}$. ∎

The lag is a scheme's own parameter, so a scheme that meets (b) with equality might still heal sooner by shortening it. Deliberate false conflicts give little cover. Suppose that each foreign spend conflicts with a given spend independently with probability $p$, and that the spend survives $n'$ of them with probability $s'$. Then $s'=(1-p)^{n'}\le\mathrm{e}^{-pn'}$, so $p\le\ln(1/s')/n'$. An adversary who mines no other spend gets $\varepsilon_c=p$.

A first message that does not spend the note escapes (b). But if it pays a fee out of the note as soon as it is mined, then by (c) a blind retry that heals gives up the largest fee that a miner could have triggered. This cost goes away if there is no such fee, if a sponsor pays it, or if the retry rules the message out by a hidden read.

Since the public test alone guards the blocks to which a spend is blind, validators must remember those blocks. Theorem 2(c) gives the least size of this *window*, and likewise of any record of paid first messages.

**Corollary 2 (state).** Take the information-theoretic game of Section 2, in the separable case.

- (a) Let each block hold $n_b$ entries of the class. Let a spend handed out at $t'$ be tested at block $t'+\mathrm{Life}$ with no added data, its entry being a function of $(C,K)$. Let it be blind to every block strictly between $t'-\mathrm{Lag}$ and $t'+\mathrm{Life}$, in the sense that it can still be proved, with the same entry, when an entry of that block is a version of the note. Let $\mathsf{Tst}$ see those blocks only through $S$ bits, and reject wrongly with probability $`\varepsilon_c<1-\eta`$. Then $`S\ge n_b(\mathrm{Life}+\mathrm{Lag}-1)\,d(\eta\Vert 1-\varepsilon_c)`$.
- (b) Suppose that $n_a$ paid first messages were mined and never completed, each distributed as the note's own would have been at that time, and that a spend at full value must succeed for an untouched note, with error $`\varepsilon<1-\eta`$. Then all the state kept about them has $`S\ge n_a\,d(\eta\Vert 1-\varepsilon)`$ bits. Here $n_a$ is at most the total paid divided by $y$.

*Proof.* Apply Theorem 2(c). In (a), the slots are those blocks, all other blocks go into $C$, and the verdict is $\mathsf{Tst}$. By blindness, acceptance in world $(e,i)$ is a double spend. In (b), the slots are the times of the first messages, and the proof of Theorem 2 allows slots of different sizes. Acceptance at full value after the note's own message pays more than $V$. ∎

## 8. Spends of several messages

Could a wallet commit first and reveal later, so that a dropped message exposes nothing? The trouble is that some message has to move the value. A censor can mine the messages before that one and drop it, and has then seen all that a later spend would have to rule out.

An *attempt* has messages $x^1,\ldots,x^r$. Each is handed out after the previous one is mined, and the adversary may drop any of them. The *pivot* is the first message whose mining moves the note's value anywhere, to a payee or to a refund. A second move of the value is a double spend, which passes with probability at most $\eta$.

**Theorem 11 (fixed pivot).** Let the pivot be a fixed index $J$. Let $v_e$ be the entries of $x^1,\ldots,x^J$ in the attempt of slot $e$, when each earlier attempt of the family had its first $J-1$ messages mined and its $J$-th dropped. Assume that $v_e$ is a function of $(C,K)$ and is *standalone*: on a chain that holds no other message of the note, an efficient program with $K$ can prove messages with entries $v_e$ that move the note's value. Let $n_J$ be the number of attempts per slot, stopped after $J$ messages and distributed like $v_e$, that the ledger admits. Let $\varepsilon$ be the error of an honest spend on a real chain, whose other entries are stopped attempts of real notes, and suppose that each real world is $\delta'$-close to the game's, as in Lemma 2(a). Then the lower bounds of Sections 3, 4 and 6 hold for these versions, under their healing hypotheses, with $n=n_J$ and with errors $\varepsilon+\delta'$ and $\eta+\delta'$. The messages that the later spend has mined before its own pivot count as sent by the key side, and oracle queries on them as made by the reader.

*Proof.* In the real worlds, let the $`M_{e,i}`$ be stopped attempts of other notes, and put all other traffic of other notes in $R$. World 0 holds no message of our note. World $(e,i)$ holds $v_e$ and no other. By the standalone property an efficient party can make this chain, and the value has moved, so the reader accepts with probability at most $\eta$. By Lemma 2(a), the game of Section 2 with these versions has errors at most $\varepsilon+\delta'$ and $\eta+\delta'$. If $\mathsf{Samp}$ draws the entries of a stopped attempt, the same holds for the game of Section 4. ∎

If the pivot is the last message, every completed spend counts toward $n_J$, and a reader that is cheaper than Theorem 1 allows cannot heal a dropped last message. If it comes earlier, only attempts that fell silent count, and Theorem 1 is vacuous once $b$ is about $n_JmT$. But $n_J$ is what the ledger admits, and someone who pays themselves can fall silent for only the fees. So unless the ledger caps silent attempts, $n_J$ is about the number of messages that a slot can hold, divided by $J$.

*Sketch: a refund under a new key.* Take two messages, a commitment and its opening. If the opening has not come by a deadline, the ledger replaces the first message by a note commitment under a new key, and records that message in a small set. The next attempt spends the new commitment. Dropped openings then appear to heal without limit, for one more read. Theorem 11 does not reach them. If the refund counts as moving the value, they come after the pivot. If it counts as the same note, later attempts are valid only on chains that hold the earlier ones, and are not standalone.

A scheme might also hide which message is the pivot, and then the censor has to guess. We analyze this for schemes that only look up labels.

**The label-lookup model.** There are public tables, and a note has one label for each. A completed attempt at epoch $e$ records the note's label in each table of a set $A(e)$, by a public function of the mined messages. A spend at epoch $t$ detects earlier spends only by looking up the note's labels in a set $\mathcal{R}(t)$ of $k$ tables. Both sets depend on the epoch only.

An attempt records at most $\sigma$ strings per table, dummies included, and nothing outside $A(e)$. Each string that an independent wallet's attempt records equals a given string with probability at most $\epsilon$. The pivot $J$ may be random and hidden, and we take $\eta=0$.

**Theorem 12 (hidden pivot).** Let $`kh<t`$, for a note born at epoch 0. There are an epoch $e$ and an adversary that interrupts the attempt at $e$ and keeps a list of at most $k\sigma$ strings, such that the following hold.

- With probability at least $1/r$, the value has not moved and the list contains the note's label for a table in $A(e')$, for some $e'\ge e+h$.
- For one fixed $e'\ge e+h$, with probability at least $1/(rk)$, the value has not moved and an attempt of the note at $e'$ either records a listed string or does not complete. If the note's labels are all recorded by one message and by no earlier one, $1/(rk)$ improves to $1/r$.
- An independent attempt records a listed string in the same table with probability at most $k\sigma^2\epsilon$.

*Proof.* Take the $k+1$ epochs $`e_i=ih<t`$, for $0\le i\le k$. Each table of $\mathcal{R}(t)$ has at most one largest $i$ for which it lies in $A(e_i)$. So some $e=e_i$ is the largest for no table, and every table of $A(e)\cap\mathcal{R}(t)$ lies in $`A(e_{i'})`$ for some $i'>i$.

The adversary draws $j$ uniformly and mines $x^1,\ldots,x^{j-1}$. It runs the recording rule privately on $x^j$, lists all the strings recorded so far in tables of $\mathcal{R}(t)$, and drops $x^j$. The messages up to $x^j$ are those of the uninterrupted run, which is independent of $j$. So $j=J$ with probability $1/r$, and then the value has not moved. Had $x^J$ been mined and the wallet fallen silent, a spend at $t$ would have to fail. So the list contains the note's label for some table of $\mathcal{R}(t)$, and that table is in $A(e)$.

There are at most $k$ choices of $i'$, so one has probability at least $1/(rk)$, and a completed attempt at $`e_{i'}`$ records that label. If the first message to record a label records them all, it is among $x^1,\ldots,x^J$. So the labels of all of $A(e)\cap\mathcal{R}(t)$ are listed, and any fixed table there gives $e'$. The last claim is a union bound. ∎

Whether some scheme holds the censor to $1/r$ is open.

## 9. Inputs and figures

[bounds.py](../../code/sets/healing-exposed-nullifiers/bounds.py) evaluates the bounds, and [its README](../../code/sets/healing-exposed-nullifiers/README.md) maps the output to the theorems. A pair such as 26 / 31 gives the figure at 100 transactions per second and then at 50,000, with two entries per transaction. We take an epoch to be 4,096 blocks of 75 s, so that $n=6.14\cdot 10^7$ / $3.07\cdot 10^{10}$ and a year has 102.7 epochs, or about 103.

Unless we say otherwise, $\varepsilon=\eta=2^{-128}$ and $\tau$ is optimized. At $2^{-256}$ Theorem 1 does not change visibly, while the factor $d_0\approx\log(1/\varepsilon)$ doubles. Since $\varepsilon$ is the probability that one honest spend fails, a scheme that allows retries may also take it much larger.

For seeded wallets the errors grow by $n_s\mathrm{Adv}$ (Lemma 2(c)). The tests there run only honest parties, which we take to be classical, but they run the chain for the note's whole life. For one year take $n_s=N=2^{32.5}$ / $2^{41.5}$, tests of $q=2^{47.1}$ / $2^{52.5}$ hash calls (the count $q_B$ below), and $\mathrm{Adv}\le q2^{-k}$, as for a random oracle keyed by a $k$-bit seed. With 256-bit seeds the term is $2^{-176}$ / $2^{-162}$, and the figures at $2^{-128}$ stand. With 128-bit seeds it is $2^{-48}$ / $2^{-34}$, or $2^{-46}$ / $2^{-31}$ over 252 epochs. The figures from Theorem 1 still stand, but at 252 epochs $d_0$ falls from 128 to about 46 / 31, and Theorem 2(a) gives a healing time of 31 / 34 epochs in place of the 35 / 36 below.

### Healing in two epochs

A year-old note with $h=2$ has $T=51$. We assume a memory of $2^{35}$ / $2^{44}$ cells of 96 bytes, which is 3.3 TB / 1.7 PB. The label-lookup model of Section 8 needs 51 reads.

| Lower bound on reads, one note alone | No table | 5 MB table | 50 MB table |
| --- | --- | --- | --- |
| Corollary 1(a), $N=102n$ | 26 / 31 | 10 / 19 | 6 / 15 |
| The same, with $H_2(\rho)$ for the last 1 | 28 / 32 | 12 / 20 | 7 / 16 |
| Random oracle: Theorem 5(a), $N=51n$, $\xi=2^{-10}$ | 24 / 29 | 8 / 17 | 4 / 13 |

The count is about inversely proportional to the length of an address, so more memory helps little. With 32 times as much, 26 / 31 becomes 23 / 28. Seven reads with no table would need $2^{143.3}$ / $2^{208.6}$ cells.

Batching helps far more. With no table, Corollary 1(b) gives 12.9 / 19.9 reads per note for a thousand notes, 8.1 / 6.8 for one block's spends (15,000 / $7.5\cdot 10^6$ notes) and 0.09 for an epoch's. For an epoch's spends, simply reading a 16-byte label of every entry once costs 17 cells per note.

The oracle row assumes $q_1=2^{17}$, $q_R\le 2^{20}$, and $q_B=2^{47}$ per year for the ledger plus $2^{11}$ per sampled entry. With $r=12$ and $(2q_B+q_R)t=2^{-11}$ we get $\xi=2^{-10}+2\delta(Q)$ and $Q=2^{81.7}$ / $2^{87.1}$. So the row applies to schemes for which $\delta(Q)$ is far below $2^{-10}$ at that many queries. As $Q$ is linear in $q_B$, it rises if mining hashes count in $q_B$, and with age. It is $2^{83.0}$ / $2^{88.4}$ at 252 epochs, and $2^{88.0}$ / $2^{93.4}$ at ten years with $q_1=2^{20}$.

The bounds on key material and hash calls are small. For one string sent to a helper, Theorem 4 asks for 6,528 bits by its first term, and 899 / 1,328 by its second. With $\kappa=1024$, $\omega=512$ and $\iota=832$, Theorem 5(b) asks for one hash call at one year, and 18 / 26 at $T=510$, just under ten years. A recursive step for every epoch, about 100 per year, is far above this.

### Healing on the budget of routed nullifiers

We take the seven lookups of [routed nullifiers](routed-nullifiers.md) in tables that cover 126, 126, 56, 35, 20, 10 and 4 epochs. A lookup in a table of $n'$ entries sends a prefix of $\lfloor\log(n'/64)\rfloor$ bits, which gives $a=170$ / 232 in all. An answer holds the matching 23-byte keys and two Merkle paths, as in Section 9 of that page. It takes 4.0 / 4.8 kB if 64 entries match, and averages 5.2 / 5.9 kB in the largest tables, where about 115 do. With paths of full length, the seven answers average 33 / 40 kB in all, and we take $b=35$ kB at both loads. That scheme heals in 129 epochs.

For a note of age $t=252$, we test each $h$ with both $(T,m)=(\lfloor t/h\rfloor,h)$ and $(\lceil t/h\rceil,t-h(T-1))$. Healing at $h$ implies healing at every larger value, so the bound is one more than the largest $h$ that fails. It depends on the bits sent and not on the number of lookups, so the table also shows seven lookups with longer addresses.

| Lower bound on $h$, in epochs | $a=170$ / 232 | $a=205$ / 268 (the memory above, in 5 kB cells) | $a=448$ (64-bit addresses) |
| --- | --- | --- | --- |
| Non-adaptive labels: Theorem 2(a) | 35 / 36 | 28 / 31 | 13 / 18 |
| Any reader: Theorem 1 | 22 / 27 | 19 / 23 | 9 / 14 |
| Random oracle: Theorem 5(a) | 17 / 21 | 14 / 20 | 7 / 12 |

At $b=33$ / 40 kB the first column is the same, except that 22 becomes 23. The second choice of $(T,m)$ needs a separable game. Without it, 35 / 36 becomes 32 / 32, and 22 / 27 becomes 22 / 26. For seven label lookups, Theorem 12 gives 36.

At the parameters given after Proposition 3, the adaptive scheme reads 1.12 bitmaps per version on average. It is 3.3 bits per version above Theorem 1, 2.3 above its form with $H_2(\rho)$, and 4.2 below Theorem 2(a). Closing the gap to Theorem 1 is open.

Take tiles of 28 / 32 epochs, $2^s=60{,}000$ and $\mathrm{E}B=6{,}000$. An error of $2^{-128}$ then needs $j_0=39$ blocks, so a version has about 80 bytes, and the scheme has $a=168$ / 222 and $b=34$ / 30 kB, inside the budget. These tiles start at the note's first epoch. On a fixed grid a note can meet one more tile, and then tiles of 32 / 36 epochs fit.

### Queries and published bits

Unlinked queries (Theorem 2(b)) need 7.7 MB / 3.8 GB per epoch of age even at $\varepsilon+\delta=1/2$. At $\delta=2^{-19}$ they need 0.146 / 73 GB, and the filter scheme of Proposition 3(c) takes 0.165 / 82 GB.

Theorem 8 is far from binding for routed nullifiers. At their budget, with $\psi=0$, we have $\ell=7.3$ / 16.3, and the part of an entry that is ever queried has $\Lambda=116$ / 161 bits, ignoring the nearly constant verdict. So $(w_0,r_0)\approx(16,23)$ / $(10,14)$, which allows $2^{40.3}$ / $2^{25.7}$ epochs against their 252.

### Waiting time and the validators' window

Routed nullifiers have a life of 512 blocks. Their lag is 3,072 blocks: 128 for finality, 2,432 to build the tables and 512 for wallets to sync. So Theorem 10(b) gives 0.875 epoch. At that lag, a scheme that heals two epochs after a spend is handed out can allow it a life of at most 1.25 epochs.

Pairs of epoch nullifiers can meet that theorem's bound, at proving work linear in the note's age. Take the [recursive design](../systems/recursive-design.md) with no expiry set. A spend anchored in epoch $e$ shows the nullifiers of $e$ and $e+1$, and is valid until $e+1$ ends. Pairs anchored two epochs apart are disjoint, so such a retry heals if it repeats no other public value of the first spend. It needs evidence for epoch $e+1$, and so comes one evidence lag after the first spend's life ends.

The wait is therefore up to two epochs plus the lag, or two epochs if the first spend waited as long for its own evidence. That design sets an earlier expiry by default. This shortens the life, and with it the bound, but not the wait for a disjoint pair.

Corollary 2(a) asks for about $n\log(1/\varepsilon_c)$ bits, in memory or on disk, per epoch of life plus lag. For two epochs that is 2.0 / 983 GB at $\varepsilon_c=2^{-128}$, or 32 bytes per transaction. If a fraction $2^{-20}$ of honest spends may fail on a false conflict, it is 0.31 / 154 GB. For comparison, the [reference payment](../../conventions.md#working-values) publishes nine 32-byte nullifiers and note commitments, or about 0.3 kB. A two-epoch window that keeps them all takes about 18 GB / 9 TB.

## 10. Ways around, and related work

The bounds leave room within their models: a server may do the reads outside the circuit, and prove once per spend. A design can also leave the models. These are sketches of how, and we prove none of them here.

- **Batch.** Notes that are checked together share their reads, and only the weaker Corollary 1(b) is known to bind a service that works this way.
- **Use public-key structure and a builder that is not local.** Entries with such structure are then outside Theorems 1, 2(a), 4, 5, 7 and 8. Our [oblivious sync with logarithmic reads](oblivious-sync-reads.md) takes this route. It works asymptotically, under lattice assumptions, and its sizes are far from practical.
- **Spend to self.** This replaces the note, where the game keeps the same one throughout.
- **Allow only a few heals.** This caps $T$, but needs wallet state that a restore from the seed alone lacks. With a single heal, Theorem 1 rules out nothing at the budget of routed nullifiers. It does cover partial healing through $\mathrm{TC}$, though we do not know how to turn that into a bound on an anonymity set.
- **Make the class visible.** If a spend shows which small class its note is in, $N$ shrinks. Accounts, bins and sets that a spend consumes and replaces all have this effect. So does the set of silent attempts in Section 8, if it is capped or the load is honest.
- **Refund or sponsor.** A refund under a new key (Section 8) is outside Theorem 11, and a sponsor who pays for the first message (Section 7) is outside Theorem 10(c).
- **Give the builder a secret.** A committee that decrypts entries on inclusion, for example, is not a public builder.
- **Retrieve privately.** Private information retrieval removes the link between queries and versions that Theorems 2(b) and 8 concern. The server's reads remain.
- **Send validators hints.** Corollary 2(a) assumes that a spend is tested with no added data.

### Related work

Private RFID authentication poses our question with the roles swapped: a server holds many keys, and must find the one behind an unlinkable message. [Damgård and Østergaard](https://eprint.iacr.org/2006/234) prove in their Theorem 1 that with only independent symmetric keys it must touch a linear number of them, which is the qualitative content of our Theorems 5 and 7. This was a conjecture of [Juels and Weis](https://eprint.iacr.org/2006/137). By Damgård and Østergaard's account, Molnar et al. had shown that dependent keys allow a logarithmic lookup, at the price that strong privacy is lost once a single tag is corrupted. [Burmester, de Medeiros and Motta](https://eprint.iacr.org/2007/402) argue that constant lookup needs a trapdoor function, much as in Theorem 6. They also consider limited linkability in its place, much like allowing a few heals.

Theorem 5 removes a random oracle from a protocol, a technique that [Haitner, Omri and Zarosim](https://eprint.iacr.org/2012/573) develop for two-party protocols without private inputs. [Lin, Mook and Wichs](https://eprint.iacr.org/2025/552) and [Hoover, Persiano and Yeo](https://eprint.iacr.org/2026/1384) prove limits of black-box cryptography for private lookups with preprocessing. The label and filter schemes of Proposition 3 follow the pattern of the blocklist lookups that [Kogan and Corrigan-Gibbs](https://eprint.iacr.org/2021/345) study. Theorem 8 has the shape of [Tuza](https://doi.org/10.1016/0095-8956%2885%2990043-7)'s set-pair bound, and [Anastos et al.](https://eprint.iacr.org/2024/1097) use a set-pair inequality to bound the cost of group keys.

Theorem 10(a, b) follows the window argument in the documentation of [Tachyon](https://github.com/tachyon-zcash/tachyon), a proposed protocol for Zcash. [Stewart et al.](https://eprint.iacr.org/2018/213) and [Marco, Talayhan and Vaudenay](https://eprint.iacr.org/2023/420) study spends that commit and then reveal, an approach that the latter trace to [Bonneau and Miller](https://doi.org/10.1007/978-3-319-12400-1_35)'s Fawkescoin (2014). Theorem 12 is a short corollary of the count in Theorem 5(b) of [routed nullifiers](routed-nullifiers.md), and its $1/r$ resembles the partial fairness that [Bailey, Miller and Sattath](https://eprint.iacr.org/2022/1318) achieve in multi-party computation.

Several designs shrink the set that a spend is checked against. [Dachman-Soled et al.](https://eprint.iacr.org/2024/1139) and [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) keep one state per client or account. [Cachin and Wicht](https://eprint.iacr.org/2025/1124) partition outputs into bins, and [Cachin, Lehnherr, Villacis and Wicht](https://eprint.iacr.org/2026/1503) analyze sets that are consumed and replaced. For credentials that are not reissued, our game also describes anonymous blocklisting without a trusted party, which [Kim et al.](https://eprint.iacr.org/2025/767) build with constant work per entry.

There are kindred lower bounds for searchable encryption with one keyed writer, by [Bost and Fouque](https://eprint.iacr.org/2019/693) and by [Patel, Persiano and Yeo](https://eprint.iacr.org/2019/1132). [Mahmoody, Qi and Rahimi](https://eprint.iacr.org/2022/1285) bound the updates in registration-based encryption, and [Christ and Bonneau](https://eprint.iacr.org/2022/1478) bound witness updates in stateless blockchains.
