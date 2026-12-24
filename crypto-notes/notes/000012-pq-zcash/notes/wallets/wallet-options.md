# Four options for stateful wallets

[Tachyon](../../01-tachyon.md)'s wallet keeps files and relies on them. What more can a wallet built from hashes and lattices offer if it does the same, while its signing device still holds only a seed and counts nothing? This page explores four options, each of which trades one cost for another.

**A shorter ciphertext** (Section 1). The first payment between two parties carries a KEM ciphertext, which is most of its on-chain bytes. We round that ciphertext more coarsely than ML-KEM does, and let an error-correcting code absorb the extra noise. With the keys of ML-KEM-1024, it shrinks from 1,568 bytes to 1,280. The price is leaving the standard, a seed that is nine bits shorter and, in our test code, 15% more time to scan the chain.

**Shared accounts** (Section 2). When signatures are checked inside a proof, a $t$-of-$`n`$ account needs no nonces and no signing rounds, because the proof can simply check $t$ ordinary signatures. The hard part is setting up the account through untrusted computers. We do it off chain, by having the members compare one 32-byte hash on their devices' screens. Here a seed is not quite enough: each member also needs a small store, such as a card, that their device reads with no computer in between. An account has up to 16 members, all of whom see its activity, and each signer sends 29 kB. On our recursive design, with honest members and an honest host that never lends a payment's witness to an outside prover, it looks, to outsiders who see no copy of its list of members, like any other account that makes the same payments, apart from timing, the members' traffic and the number of wallets that watch it. At some thresholds, a malicious collector of the signatures can have a debt paid twice.

**Proving before signing** (Section 3). A proof that checks a signature must wait for that signature. But the device can certify a stock of keys in advance. The wallet's proof then checks only a certificate, and the signature travels beside it. A single owner with keys in stock has nothing left to prove after approving, and nothing is added on chain. In exchange, every payment is relayed with 3.1 to 16.8 kB more, depending on the signature scheme, and those who combine proofs have more work to do.

**Paying by token** (Section 4). For a payee who is paid often, the device can commit in advance to a booklet of secrets, and approve a payment by revealing one. It then sends under 0.5 kB in place of a 29 kB signature. This option is a sketch, and it needs the payee to be fixed beforehand. We prove that, under a few conditions, a protocol which leaves the payee free, and stops theft even when the payer's and payee's hosts collude, is already a signature scheme.

Section 5 points to options on other pages, and Section 6 lets a light wallet check a server's claim about the tip of the chain.

## The setting

A wallet has two parts. The *device* holds the seed, and the *host* is the untrusted computer that keeps the files and makes the proofs. The host lays out a payment as a *plan*. The user gives an *approval* on the device, whose *reply* is a function of the seed and the request alone. The host then proves the plan. It may do so more than once, for instance to raise the fee, and each proved instance is a *version*. To hand a version to strangers is to *release* it. A plan is *lent* if its witness goes to an outside prover.

We hold the options to four requirements.

- A host's files may be lost, rolled back or cloned. That may cost a resync or a stated leak, but never funds. We call a note *recoverable* if it can be found from keys and the chain alone.
- No key that a device signs with may weaken with use.
- The members of a shared account may keep backups and session memory, as they do under the threshold scheme FROST, which [Gouvêa and Komlo](https://eprint.iacr.org/2024/436) extend to rerandomized keys.
- The chain must not show an account's *custody*, such as whether it has one owner or several.

The options are for two of our ledger designs, and we keep the notation of each.

[The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. A transaction is a *bundle* of *actions*, which are spends and outputs, and its identifier is the *txid*. The actions come in *groups* of four, and group $j$ publishes a commitment to them, its *descriptor* $D_j$. Two statements are proved for each group. The *action statement* says that the actions are valid at an *anchor*, a commitment to a recent state of the chain. (Each anchor lies in an *epoch* of 4,096 blocks, and the *nullifier* that marks a note as spent changes with the epoch.) The *authorization statement* says that the account's keys signed the txid. They sign with our [*hash signer*](../signing/recursive-hash-signer.md), which is stateless and allows $2^{64}$ signatures per key.

[The flat design](../systems/flat-ledger-theorems.md) has no recursion. Each payment has one proof, and validators derive its challenges from digests on chain.

A wallet tells a payee about a new note in the transaction's *memo*. The recursive design comes with a *scanning wallet*, which is stateless and tries to decrypt every memo. We mostly build on [the *recursive wallet*](stateful-light-wallet.md), which is stateful and looks up its payments on servers. Its counterpart for the flat design is [the *flat wallet*](../systems/flat-ledger-memos.md). [A separate comparison](file-keeping-wallet.md) sets these two beside Tachyon's wallet, and the gaps that it finds in bytes and features remain with any of our options.

Our proofs cover classical attackers, and treat hashes as ideal or as free of collisions. Most also assume unforgeable signatures. On the recursive design they assume [*extraction*](../../07-recursion.md), which says that a witness can be extracted from each accepted proof. Where privacy is at stake they assume *witness indistinguishability*, which says that proofs of one statement from two valid witnesses cannot be told apart, or that proofs can be simulated. The proofs are on paper, and [the code](../../code/wallets/wallet-options/README.md) has a test implementation of the KEM and small models of the rules.

Throughout, $H$ is a hash with a separate domain for each use, and $F$ is $H$ under a key. Other letters are local to a section. Times on the recursive design are for its 128 kB variant, with the 81 kB variant in parentheses; the variants are named for the sizes of their proofs.

## 1. A shorter ciphertext

An ML-KEM ciphertext is a vector $u$ of $k$ polynomials and one more polynomial $v$, each with 256 coefficients modulo $q=3329$. ML-KEM-1024 has rank $k=4$, and it rounds the coefficients of $u$ to 11 bits and those of $v$ to 5. We round them to 9 bits and 4, and call the result the *cut KEM*.

Coarser rounding means more noise. In ML-KEM each coefficient of $v$ carries one bit of a secret seed, and decryption fails as soon as the noise in any one coefficient passes $q/4$, or about 832. We give nine of the 256 bits to a code in which any two codewords differ in at least four places. One stray coefficient can then be outweighed by the others, and decoding succeeds whenever the four largest noise values, in absolute value, sum to less than $q$. Suppose that they are 1,000, 500, 400 and 400. ML-KEM would lose a bit to the first, but their sum is only 2,300, so the code recovers the seed.

We also add two offsets before rounding. The first is secret, and it makes the ciphertext look like uniform bytes. The $q$ residues do not divide evenly among $P=512$ levels, so plain rounding favors some levels. But if $y$ is uniform modulo $q$ and $j$ is uniform below $P$, then $Py+j$ is uniform modulo $Pq$, and that range splits exactly into $P$ runs of length $q$. The second offset is a public *dither* $t$, as in the work of [Lyu, Liu and Ling](https://eprint.iacr.org/2024/714) on learning with quantization. It makes the rounding error independent of the value being rounded, which lets us bound the failure rate.

### The cut KEM

The ring, the modulus $q$, the key pair $(\mathsf{ek},\mathbf{s})$, the matrix $A$ and the noise are those of FIPS 203. The rank $k$ is 4, as in ML-KEM-1024, or 3, as in ML-KEM-768. We round $u$ to $P=2^9$ levels, and $v$ to $P_v=2^4$ levels at rank 4 or $P_v=2^3$ at rank 3. The whole network uses one choice, fixed at genesis and named by a parameter string $\mathsf{par}$ that enters key derivation.

Each public key fixes its own dithers. Reducing 32-bit words of a hash $H'(\mathsf{ek})$ gives a value $`t<Pq`$ for each coefficient of $u$, and a value $`t_v<q`$ for each coefficient of $v$.

**Encapsulation** starts from a 247-bit seed $\mu$.

1. Expand $G(\mathsf{par},H(\mathsf{ek}),\mu)$, a hash with a long output, into the shared key $K'$, the encryption secret $r$, the errors $e_1$ and $e_2$, and an offset $j$ for each coefficient. The offsets are below $P$ for $u$, and below $P_v$ for $v$.
2. Compute $u=rA+e_1$, and send each of its coefficients $y$ as $b=\lfloor(Py+j+t)/q\rfloor\bmod P$.
3. Compute $v$ as ML-KEM would for the zero message, and round it in the same way, with $P_v$ and $t_v$.
4. Encode $\mu$ with the Reed–Muller code $[256,247,4]$, and add $P_v/2$ times the codeword to the rounded $v$. This completes the ciphertext $c$.

**Decapsulation**, or Dec, undoes these steps.

1. Decompress each coefficient $b$ of $u$ to $\lfloor qb/P\rfloor$, and each coefficient $b$ of $v$ to the integer nearest $qb/P_v$.
2. Compute $z=v-u\cdot\mathbf{s}$, and add the correction $(\mathbf{s}\cdot(2t-q+1)+(P/P_v)(q-P_v-2t_v))/(2P)$, rounded to integers.
3. Decode $\mu$ from the values $q-4\lvert z\rvert$, with $z$ reduced to lie between $-q/2$ and $q/2$. The sign of each value suggests a bit of the codeword, and its size says how firmly.
4. Encapsulate again from $\mu$. Return $K'$ if the result is $c$, and otherwise reject.

Step 1 ignores the dither, so a wallet with many keys decompresses a ciphertext once for all of them. The correction in step 2 makes up for that. It depends only on the key, and is cached. Step 2 of encapsulation needs no division. If $w\equiv Py+j+t\pmod q$ is small, then $b=\lfloor w/q\rfloor+(j+t-w)q^{-1}\bmod P$, as in the compression identity of [note 000003](../../../000003-fast-mlkem-mldsa/README.md#ml-kem-arithmetic). An implementation must run in constant time and validate $\mathsf{ek}$, and all implementations must compute the same bits.

### How often it fails

**Lemma 1.1 (failure).** For each seed $\mu$, the probability that decoding fails, averaged over keys and the outputs of the hashes, is $\delta\le 2^{-204}$ at rank 4 and $\delta\le 2^{-195}$ at rank 3. This does not assume that the noise coefficients are independent. With the hashes as random oracles, an adversary who makes $Q$ queries and chooses the seed finds a failure under an honest key with probability at most $Q\delta$. If it also chooses the seed from which the key is generated, the bound is $Q^2\delta$. Here $Q$ also counts the queries of the final key generation and encapsulation.

*Proof.* We write the decoder's input as a codeword plus noise, show that small noise decodes, and bound the probability of large noise. The last two steps are those of Theorem 2 on [the first page of our diversified KEM](../delivery/diversified-kem.md), at other parameters. Take the dithers to be exactly uniform until the end.

*The noise.* Take a coefficient $y$ of $u$. For fixed $(y,j)$, the residue of $Py+j+t$ modulo $Pq$ is uniform. Write it as $qb+\varrho$ with $`\varrho<q`$, and write $qb$ as $P\lfloor qb/P\rfloor+\varsigma$, so that $\varrho$ is what rounding drops and $\varsigma$ is what decompression drops. Then $b$ and $\varrho$ are independent and uniform, and $\varsigma=qb\bmod P$ is a bijection of $b$, since $q$ is odd. So $j$, $\varrho$ and $\varsigma$ are independent, uniform and independent of $y$. Modulo $q$, the decompressed coefficient is

```math
y+\frac{t+j-\varrho-\varsigma}{P}=y+\frac{2t-q+1}{2P}+\varepsilon_u,\qquad\varepsilon_u=\frac{j-\varsigma}{P}-\frac{\varrho-(q-1)/2}{P}.
```

On $v$, the dither $t_v$ makes the part $\varrho$ that rounding drops uniform below $q$, for fixed $(y,j)$. A coefficient that carries the bit $x$ of the codeword decompresses to $y+xq/2+(t_v+j-\varrho)/P_v$, up to 1/2. The correction in step 2 removes both dithers and the means, again up to 1/2. With the public key $A\mathbf{s}+\mathbf{e}$, this leaves $z=xq/2+\xi$ modulo $q$, where

```math
\xi=r\cdot\mathbf{e}-(e_1+\varepsilon_u)\cdot\mathbf{s}+e_2+\varepsilon_v+o,\qquad\varepsilon_v=\frac{j-(P_v-1)/2}{P_v}-\frac{\varrho-(q-1)/2}{P_v},
```

and no coefficient of $o$ exceeds 1 in size. The terms $r,\mathbf{e},\mathbf{s},e_1,e_2,\varepsilon_u,\varepsilon_v$ are independent, and their distribution does not depend on $\mu$.

*Small noise decodes.* Negate the value $q-4\lvert z_i\rvert$ where the true bit is 1. It is then at least $q-4\lvert\xi_i\rvert$. So if the four largest $\lvert\xi_i\rvert$ sum to less than $q$, any four of these values have a positive sum. That is the condition under which the recursive decoder in Appendix A of that page returns the codeword.

*Large noise is rare.* Let $\kappa$ range over the ring elements with four coefficients $\pm 1$ and the rest zero. A failure has $\langle\kappa,\xi-o\rangle\ge\theta=q-4$ for some $\kappa$. Call $V$ a *proxy* for a variable $X$ if $\mathbb{E}e^{aX}\le e^{Va^2/2}$ for all $a$. A noise coefficient of FIPS 203 is a sum of four terms $\pm\frac{1}{2}$, and has the proxy 1. A uniform variable on $n$ points at spacing $h$, centered on zero, has $\mathbb{E}e^{aX}=\sinh(nx)/(n\sinh x)$ with $x=ah/2$. This is at most $\sinh(nx)/(nx)$. By the product formula $\sinh x=x\prod_i(1+x^2/i^2\pi^2)$ it is also at most $e^{(n^2-1)x^2/6}$, which gives the proxy $(n^2-1)h^2/12$. So the coefficients of $e_1+\varepsilon_u$ have the proxy $V_u=1+\frac{1}{6}+(q^2-1)/12P^2$, and those of $e_2$ with the offset $j$ have $\frac{13}{12}$.

The determinant bound in the proof of that theorem handles the $2k$ products of independent ring elements. With $D=q/P_v$, Markov's inequality bounds the probability of failure by

```math
\sum_{\kappa}\min_{\tau}e^{-\tau\theta+13\tau^2/6}\Big(\frac{\sinh(\tau D/2)}{\tau D/2}\Big)^4\prod_{\omega}\big[(1-\tau^2|\kappa(\omega)|^2)(1-\tau^2V_u|\kappa(\omega)|^2)\big]^{-k},
```

where $\omega$ takes one root of $X^{256}+1$ from each of the 128 conjugate pairs, and $\tau>0$ keeps every factor positive. As there, the sum is 128 times the sum over the $8\binom{255}{3}$ elements with constant coefficient $+1$.

A dither below $m$ that is reduced from a 32-bit word takes no value with more than $\lceil 2^{32}/m\rceil m/2^{32}$ times the uniform probability. The product of these factors over all coefficients multiplies the bound, and costs under 0.09 bit. [We compute](../../code/wallets/wallet-options/cut-kem/failure_bound.out) the total in floating point, as below $2^{-204.3}$ at rank 4 and $2^{-195.3}$ at rank 3.

*Chosen seeds.* The event of large noise depends on the key, its dithers and the output of $G$, and not on $\mu$. Each new query to $G$ has an output that is independent of the key, so a union bound over $Q$ outputs gives $Q\delta$. If the adversary chooses the key's seed, take the union over pairs of a seed that it queried and an output of $G$. A key and its dithers are fresh unless one of the values that key generation hashes was queried before the seed was. That has probability below $Q^22^{-250}$, which the gap between the computed and the stated bounds absorbs. ∎

Both bounds on $\delta$ are below the rates that FIPS 203 estimates for ML-KEM at the same ranks, $2^{-174.8}$ and $2^{-164.8}$.

### Security

The security proof needs ciphertexts to be hard to guess, even under a public key that the adversary made up.

**Lemma 1.2 (spread).** Model $G$ and the expansion of the matrix $A$ as random oracles. Except with probability $2^{-366}$ over the matrix oracle, for every $\mathsf{ek}$, a fresh output of $G$ gives no ciphertext with probability above $2^{-400}$. Except with a further probability $2^{-398}$ over $G$, for every $\mathsf{ek}$, a uniform seed $\mu$ gives no ciphertext with probability above $2^{-239}$.

*Proof.* We bound the probability that two independent outputs of $G$ give the same rounded $u$. Let their encryption secrets be $r$ and $r'$, and suppose first that $f=r-r'\ne 0$. Some entry of the vector $f$ is a nonzero polynomial with coefficients at most 4 in absolute value, so its field norm is at most $64^{256}$. Modulo $q$ the ring splits into 128 fields of size $q^2$, and the norm lets the polynomial vanish in at most 65 of them. So $fA$ takes no value with more than $q^{130k}$ times the uniform probability.

If the two rounded vectors agree, then each coefficient of $fA$ is confined to 15 values, whatever the dither. Adding the case $r=r'$, the collision probability is at most $2^{-1422}$ on average over $A$. A ciphertext of probability $2^{-400}$ would make the collision probability at least $2^{-800}$. Markov's inequality and a union bound over the $2^{256}$ matrix seeds give the first claim.

For the second, take a union bound over all keys and ciphertexts. The probability that some 146 seeds $\mu$ give one ciphertext is at most $2^{-398}$, and $`145/2^{247}<2^{-239}`$. ∎

The main theorem says that keys and ciphertexts look uniform, even to an adversary who can ask for decapsulations. In the *real game* there are $N$ honest key pairs, whose secret keys are never revealed. The adversary asks for *challenges*, each an honest ciphertext with its $K'$, under keys that it chooses adaptively. It gets at most $n_1$ per key and $n_C$ in all. It also makes $Q$ oracle queries and $Q_D$ calls of Dec, and it sees when Dec rejects. In the *ideal game* the public keys, the challenge ciphertexts and their $K'$ are all uniform. There Dec uses no secret key. It answers from the table of challenges or, failing that, from the log of queries to $G$.

**Theorem 1.3 (simulation).** Model the hashes as classical random oracles. Let $\varepsilon_L$ be the advantage against $\mathrm{MLWE}(k+1,k,2)$, the Module-LWE problem with $k+1$ samples, rank $k$ and noise parameter 2 as [Bos et al.](https://eprint.iacr.org/2017/634) define it for Kyber, in the adversary's time plus that of $Q$ encryptions. With $\delta$ the average failure probability, the real and ideal games differ by at most

```math
\varepsilon_K=(Q+n_C)(N\delta+n_1 2^{-246})+2N(1+n_1)\varepsilon_L+(Q+N)N2^{-254}+Q_D2^{-399}+2^{-366}.
```

*Proof.* We move from the real game to the ideal one in four steps.

1. Answer Dec from the table and the log. This changes an answer only if the randomness of a query or a challenge fails to decode, which we sum over the keys, or if a ciphertext is valid under an output of $G$ that nobody has read, which Lemma 1.2 bounds.
2. Draw the challenges' outputs of $G$ privately. This shows only if a challenge's seed is queried or repeated.
3. Draw each honest key's matrix seed, secret and noise privately, and program the matrix oracle at that seed. This shows only if a matrix seed was already queried, if a key's own seed or its noise seed is ever queried, or if one of these seeds repeats. That has probability at most $(Q+3N/2)N2^{-256}$.
4. Using Module-LWE, replace each public key by a uniform one, and then do the same for the samples in each challenge.

Now each $Py+j$ is uniform modulo $Pq$, and likewise on $v$. So the challenges are uniform bytes, independent of their seeds, and the event of step 2 has probability at most $(Q+n_C)n_12^{-247}$. That event is visible in the log, so the same replacements carry its bound back to step 2, which doubles those terms. The count also needs the honest keys to differ in $H(\mathsf{ek})$, which fails with probability at most $N^22^{-256}$. That and twice the term of step 3 sum to at most $(Q+N)N2^{-254}$. ∎

We keep ML-KEM's lattice parameters, and make no allowance for the factor $2N(1+n_1)$ that the reduction loses. Lemma 1.4 below takes $n_1=n_c$. With $N=n_c=2^{40}$, the counts that [the recursive pruned ledger](../systems/recursive-pruned-ledger.md) takes for its failure term, the factor is $2^{81}$. As a heuristic, read $\varepsilon_L$ as running time divided by [the cost of the best attack at core-SVP rates](../../code/shared/lattice_prices.out), which is about $2^{174}$ at rank 3 and $2^{242}$ at rank 4. Then the term [reaches 1](../../code/wallets/wallet-options/cut-kem/bound_terms.out) near times $2^{93}$ and $2^{161}$. The seed is also nine bits shorter than ML-KEM's. A search for the seed of one ciphertext takes $2^{247}$ tries in place of $2^{256}$, or about $2^{123.5}$ in place of $2^{128}$ by Grover's algorithm. So at rank 4 the count of tries is below that of a key search on AES-256, which defines NIST's category 5.

[Duman et al.](https://eprint.iacr.org/2021/1351) analyze a related transform for many users and for quantum queries. Theirs rejects implicitly, while the cut KEM rejects explicitly and has only our classical bound. The notion of Theorem 1.3 is close to the strong pseudorandomness of [Xagawa](https://eprint.iacr.org/2021/1323), here for many keys and challenges. [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086) map ML-KEM's own keys and ciphertexts to uniform bytes. Our public keys are those of FIPS 203, which look uniform modulo $q$ but not as bytes.

The cut KEM can also serve the scanning wallet. The privacy of that wallet's memo is Theorem 13 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md). That theorem needs one of two things: (i) that even the adversary's addresses hold keys that key generation could have produced, or (ii) a change to one of the memo's masks. Lemma 1.2 covers every key, so we need neither.

**Lemma 1.4 (the scanning wallet's memo).** Let every memo version use the cut KEM, with the first 247 bits of a word as its seed, and let wallets drop a ciphertext that Dec rejects. With classical random oracles, that Theorem 13 holds in its own game with neither hypothesis (i) nor its alternative (ii), and with

```math
\varepsilon_K+n_cZ2^{-239}+(Q+Z)n_c2^{-399}+2^{-365}
```

in place of its KEM terms. The counts $n_c$, $Z$ and $Q$ are those of that theorem, with $Q$ also counting all queries to the KEM's hashes. The term $\varepsilon_K$ is taken with $N$ its bound on honest keys, $n_1=n_C=n_c$ and $Q_D=Z$.

*Proof.* Theorem 13 is the oracle case of Corollary D1 in Part II of [the privacy proofs for the recursive design](../zero-knowledge/recursive-privacy-liveness.md), which rests on Theorem D there. We use the terms of that theorem's proof, and change only the steps that touch the KEM.

*The common game.* Let the public keys that $\mathsf{S}$ holds for hidden keyrings be uniform, and let the ciphertexts of closed entries be uniform bytes. Under a hidden key, Read runs the Dec of our ideal game, which answers from the log of queries to the KEM's hash $G$ and tests validity. None of this depends on the side.

*Games 1 and 2* stay as they are, with three changes to the flags. A5 covers exposed ciphertexts, as it does under (i), so Lemma M2(a) holds with no exception. B1 is raised when a trial meets it, which is all that Lemma M3 uses. Case (v) of B2 goes, because In always tests validity. After game 2, the seeds of hidden keys and the seeds $\mu$ of all honest ciphertexts are samples.

*Game 3* drops B0 and B2, which are bounded in game 2 as before, and with them the trials of Out, change fields and mints. It keeps B1 as a flag.

*Game 4.* Nothing in the game shows a hidden secret key or the seed of a closed ciphertext. So game 3, flags included, touches them only through public keys, closed ciphertexts with their shared secrets, and calls of Dec. It is therefore an adversary in the game of Theorem 1.3, which asks for a challenge whenever a plan needs a closed ciphertext and makes at most $Z$ calls of Dec. It computes exposed ciphertexts, and trials under viewed keys, by its own queries to $G$. Passing to the ideal game costs $\varepsilon_K$. Now each closed ciphertext and its shared secret are uniform and independent, so game 5 and Lemma M5 go through unchanged.

*The flags in the last game.* Only A5 and B1 concern the KEM. The oracles $G$ and the matrix expansion are still uniform, so both claims of Lemma 1.2 hold except with probability $2^{-366}+2^{-398}$.

- A5 for a closed ciphertext needs a uniform string of at least 7,680 bits to equal one of at most $Z$ others.
- An exposed ciphertext is made from a sample $\mu$, under a well-formed key of the adversary's choice. Fix the whole table of $G$. Until the ciphertext is released or raises A5, the view is independent of $\mu$. By the second claim of Lemma 1.2, it equals any one of $Z$ others with probability at most $2^{-239}$.
- For B1, the table answers a closed ciphertext under its own key. Under another key it is valid only if it is also a challenge there, which is A5, or if some query to $G$ encrypts to it. A query made before it was drawn does so with probability $2^{-7680}$, and a later one with probability at most $2^{-400}$, by the first claim.

These sum to the terms after $\varepsilon_K$. The proof of Theorem D uses (i) only to bound A5, and neither its other terms nor the proof of Corollary D1 involve the KEM. ∎

### Masked openings

A stateful wallet does not need a ciphertext on every payment. A payer's first payment to an address, the *opening*, carries one and sets up a *channel* with a key $K$. Later payments use that key. So that the payee can find openings, the address lists a few short *labels*, and each opening shows one of them.

A payer who has lost their files should be able to find $K$ again, so we derive the KEM seed from the payer's own key, the address and the label. The ciphertext is then fixed for good, and a decoding failure would strand the channel. A payer who has to post an opening again also repeats its ciphertext. That tells everyone that the two openings have the same payer. A repeated label already shows that they go to one address, which says as much if each payer has an address of their own. But when several payers share an address and its few labels, it is the ciphertext that links the openings to one payer.

The remedy in that case is to mask the ciphertext with a pad that changes with the transaction. The payee must remove the pad before decapsulating, so we key it with the address's *fingerprint* $\varphi$, a hash of the address string. Let $\mathsf{ovk}$ be the payer's outgoing viewing key, and $D$ the bundle's last descriptor. Then

```math
\begin{aligned}\mu&=H(\mathsf{ovk},\text{address string},\text{label number}),\\ \text{posted bytes}&=c\oplus F(\varphi;D,\text{label}),\\ K&=H(\varphi,\text{label},H(c),K').\end{aligned}
```

The last line binds the KEM's key $K'$ to the address, the label and the ciphertext. The rest follows the recursive wallet. In particular, the payer checks the address against $\varphi$, the randomness behind $D$ and each new note's nonce $\psi$ is derived from a fresh secret and the whole request, and the payee accepts $K$ only if it opens a note in that bundle.

Whoever knows the address, or just its fingerprint, can find its openings and unmask them. That includes every other payer, so the channel key's secrecy cannot rest on the mask.

**Theorem 1.5 (channel keys).** Take the model and counts of Theorem 1.3, with one challenge for each honest channel, whose $K'$ is withheld: on that ciphertext under its payee's key, Dec says only that it is valid. Let files be lost, rolled back or cloned. To an adversary who has neither the payee's incoming viewing key $\mathsf{ik}$ nor the payer's $\mathsf{ovk}$, even one who knows the address string, the keys $K$ of honest channels are indistinguishable from uniform, up to $\varepsilon_K+2Qn_C2^{-256}$. Such an adversary may learn each opening's label and position, and which openings repeat one another.

*Proof.* The reduction knows $\varphi$, and makes the pads itself. Until $\mathsf{ovk}$ is queried, $\mu$ is uniform. Theorem 1.3 then makes $K'$ uniform, the adversary is never shown it, and until $K'$ is queried, $K$ is uniform too. ∎

The bound takes the key pairs and each $\mathsf{ovk}$ to be fresh, and $K'$ to have 256 bits. A wallet derives the key pairs from $\mathsf{ik}$, both viewing keys from the view root, and that from the seed. With $n_W$ such honest words of 256 bits, this adds $(Q+n_W)n_W2^{-256}$, for a query that holds one of them or for two that are equal. The keys that the adversary holds must be fixed from the start, since a uniform challenge cannot be opened later.

[The flat wallet](../systems/flat-ledger-memos.md) masks its openings in nearly this way, with a digest of the KEM key in place of $\varphi$. The recursive wallet does not, and a mask alone would not help it, since its openings also show a tag of the channel. Both hash a salt into the seed, which Theorem 1.5 does not cover.

Theorem 1.5 is about keys, as openings carry them. The recursive wallet's state posts also list a payee's channel keys, masked only by its change key, so whoever holds that key reads them there. That the mask keeps openings unlinked on chain is part of Theorem B′ of the flat wallet. Equal labels, equal requests, positions and lengths still show.

### Sizes and times

The ciphertext takes 1,280 bytes at rank 4, against 1,568 for ML-KEM-1024, and 960 bytes at rank 3, against 1,088 for ML-KEM-768. At rank 4, the recursive wallet's opening shrinks from [2,076 bytes](stateful-light-wallet.md) to 1,788, counting the payment's body and memo. A scanning wallet's payments all carry a ciphertext, and shrink from 2,272 bytes to 1,984.

Scanning takes a little longer. That wallet tries each ciphertext under its account's eight keys, [sharing one re-encryption among them](../delivery/trial-decapsulation.md). At rank 4, [our test code](../../code/wallets/wallet-options/cut-kem/shared_trial.c) [takes](../../code/wallets/wallet-options/cut-kem/shared_trial_times.out) 10.1 µs per ciphertext, against 8.8 µs with ML-KEM's rounding, or 15% more. Each time is the fastest of 300 runs, with AVX2 on one core of a Xeon 8375C. The tuned scanner of that page takes 6.7 µs, to which the same 1.3 µs would add about 20%.

Others have also used codes to shorten ML-KEM-1024. [Paiva et al.](https://eprint.iacr.org/2024/1243) tailor codes to its noise and reach 1,440 bytes. [Liu and Sakzad](https://eprint.iacr.org/2025/1583) combine ciphertext packing with lattice codes and reach 1,312 to 1,408 bytes, with 12 kB public keys. Both analyze failures without assuming independent noise.

## 2. Shared accounts

With curves, the members of a $t$-of-$`n`$ account would use FROST to produce one signature together. The recursive design can do something simpler, because it checks signatures inside a proof. The *account key* $\mathsf{avk}$ commits to a threshold $t$ and a list of keys, whose positions we call *seats*. The proof shows that the keys in $t$ different seats signed.

This moves the difficulty to setup. Suppose that Alice, Bob and Carol want a 2-of-3 account, and their devices learn one another's keys through their hosts. A malicious host can give Alice's device a list in which the other two keys are its own, and then spend whatever is paid to the resulting address. Or it can give everyone the right list and later withhold it. Alice and Bob cannot spend without the list, and if Carol's seed is lost, they cannot rebuild it.

So the members must agree on the list, and each must keep a copy that no host can touch. One comparison settles both. Each device reads its owner's copy directly, and displays a hash of the account key together with that copy. If the hashes match, the members have the same account and every backup is right. Nothing goes on chain, unlike in [our other setup, by one payment](paying-once.md).

### Setup on the recursive design

Each member derives a signing key and a secret *part* from their seed and a hash of three things: the ledger's identifier, the name of the signature scheme and the name of the account. The member's *key leaf* is the hash of their key that will sit in the account's Merkle tree, and their *entry* is the pair (key leaf, part). The *roster* $R$ consists of the account's name, $t$ and the entries in increasing order, and takes $64n+48$ bytes.

The roster determines the account. Its *view root*, from which all viewing keys are derived, is $\mathsf{vr}=H(R)$. As in [the recursive design](../systems/recursive-design.md), $\mathsf{avk}$ commits to $t$, the root of the key leaves and a hash $\mathsf{hv}$ of $\mathsf{vr}$. So whoever finds a copy of the roster can view the account, but cannot spend from it.

**Store assumption.** Each member has a *store*, such as a card, a printout or flash memory, which their device reads with no host in between. Things are only ever added to a store, even after a failed comparison.

A device never takes its own entry on trust. It is given bytes $X$, which claim to be the roster, and a seat, and it writes its own entry into that seat to make $R$. It checks that $2\le t\le n\le 16$, that the ledger admits this $t$ and that the entries are in order. It shows the name, $t$ and $n$, and waits for approval. It can then compute the *check word* $W$ and the *join tag* $\tau$:

```math
W=H(\mathsf{avk},X),\qquad\tau=F(\mathsf{seed};W).
```

The device has four calls.

- **Pair** outputs the member's entry.
- **Join** starts with the member adding to their store the roster $X$ that the host offers, before any comparison. The device reads $X$ from the store and displays $W$. All $n$ members compare their words. If a member confirms that they are equal, the device adds $\tau$ to the store. The members repeat this until all have done so.
- **Show** requires $\tau$. It displays an address and $W$. Before letting a host issue addresses, the user checks that it shows the same $W$.
- **Sign** requires only $R$. It runs the recursive design's checks on the whole bundle, and builds the outputs and the memo itself, following Section 5 of [the recursive wallet](stateful-light-wallet.md). It allows no input from the *transparent pool* of public coins. It also rules out three features of Appendix A, Section 7 of [that design's specification](../systems/recursive-design-specification.md): one-time account keys, transparent keys and transparent outputs kept by the account. Along with the signature, the reply opens the member's key leaf.

The join tag is how a device with no memory knows that the comparison took place. Showing an address needs it. Spending does not, so losing a store does not by itself lock anyone out.

Both $W$ and $\tau$ are whole words of 32 bytes, and the members must compare all of $W$. Malicious hosts know the entries and choose the roster that each device reads. So if two or more members are honest, the hosts can find two false rosters whose words agree in $w$ given bits, with about $2^{w/2}$ hash evaluations made in advance.

In the security game, the adversary controls all hosts and connections, and $`f<t`$ of the members. A member hears "equal" only if all honest members put in the same word and mean the same account, and the adversary may always turn the answer into "no". Each name is used for one account. An address's fingerprint is *good* if an honest member read it on their own device, an honest host issued it, or $t$ devices agreed on it. A note is *paid* to the account if it was made out to a good fingerprint, or kept back, as change is, from inputs that were paid.

**Theorem 2.1 (setup).** Make the store assumption, and take the witness of each accepted proof as given. Unless the adversary finds a collision, forges a signature or guesses a join tag, the following hold.

(a) If an honest device has made a join tag on $W$, then its roster $R$ has the intended $t$ and $n$, and holds each honest entry in a seat of its own. If at least two members are honest, then the $X$ that each honest device read in that Join equals $R$, so every honest store holds a copy of $R$.

(b) Paid notes belong to the $\mathsf{avk}$ of such a roster. They move only if $t-f$ honest members approved the txid, and only within the approved payees and fee cap.

(c) Any $t$ honest seeds, that $R$ from any source, and the chain suffice to run the recursive wallet's resync from genesis. They also suffice to sweep the account, if someone holds the *epoch trees*, the sorted records of past epochs against which a note is proved unspent.

*Proof.* (a) The tag was made on hearing "equal", so every honest device displayed $W$. That word fixes $X$ and $\mathsf{avk}$, and so $\mathsf{hv}$, $\mathsf{vr}$ and $R$. Honest key leaves differ, so their seats do. Each device changed $X$ only in its own seat. If two devices with different seats arrive at the same $R$, then neither changed anything, and $X=R$. The remaining seats number $f$, counting any whose key was made to accept an honest member's signatures.

(b) Every good fingerprint goes back to an honest device that checked its join tag. Kept notes belong to the same $\mathsf{avk}$ as the inputs. No value enters from the transparent pool, so signing under a false roster can keep in that roster's account only what was there already. Finally, the authorization statement needs $t$ distinct seats, each of which is in the adversary's hands or signed for this txid and $\mathsf{avk}$ (Theorem 9 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md)).

(c) The view root and the Merkle paths come from $R$, the keys come from the replies, and Sign reads no tag. ∎

If every honest store is lost, all $n$ seeds, the name and $t$ rebuild $R$, but one lost or withheld seed then burns the funds. There is no resharing, so a change of members means a new account. [Two searches](../../code/wallets/wallet-options/README.md) over what malicious hosts can do in two attempts to join find no loss under these rules, and show what each rule prevents.

### Running the account

One host, the *coordinator*, runs [the recursive wallet](stateful-light-wallet.md) on $\mathsf{vr}$ and collects the members' replies. It proves authorization itself, and keeps its fresh randomness and its file private. Signing takes one round trip and no session memory, where FROST takes two and keeps nonces between them. In exchange, each signer sends [29 kB after 6–9 s](../systems/recursive-design.md), while a FROST signer sends three group elements or scalars per spend.

Most of the recursive wallet's safety results carry over, because they hold against any host. One needs more. A later payment on a channel can be found only if the channel's opening is mined on the same chain, so the wallet proves it at an anchor that already contains the opening. But the signature covers neither the anchor, nor the epoch, nor the exact fee. The recursive wallet therefore assumes, in its Assumption (N), that nobody else can prove the payment afresh at a different epoch, or at an anchor that does not extend the original one. Here the other members know the viewing keys and see the requests, and we extend the assumption to the fee.

**Assumption (N⁺).** Take an account with an honest join tag. Give the adversary its roster $R$, the seeds of $`f<t`$ members, and the requests, the replies and the released versions of a plan that an honest coordinator makes, keeping its randomness secret, and never lends. Except with small probability, any version of that plan that is mined still has the epoch and fee of some released version, and that version's anchor or a later one on the same chain.

A later anchor is allowed because anyone may *lift* a proof to it. The assumption is plausible because a fresh proof would need a preimage that only the coordinator knows, either of an output's nonce $\psi$ or of the value $\rho$ from which the bundle's nonces are derived. For that, the plan's last group must have an output or be the first to open $\rho$, which the rule in Section 5 of the recursive wallet ensures.

That wallet's Claim 11.2 makes this argument for (N). The same argument covers the fee, which is a public input of the action statement. It also covers a shared account, since each quorum contains an honest device, and devices see only requests, which omit the preimages. But its hypotheses include (SE), or *simulation extraction*, which extracts from an adversary who has seen released proofs without their witnesses. That is unfalsifiable, so we keep (N⁺) as an assumption.

The next theorem uses a few more of that wallet's terms. Payments on a channel are numbered, and number 0 carries the opening. The host picks the number, so a malicious host can hide a payment from its payee by skipping the opening. The repair is a *late opening*. A note is recoverable if it is in its owner's *recovery function* Rec. To *void* a pending payment is to make it impossible to mine before it would have expired.

**Theorem 2.2 (safety and recovery).** Take an account with an honest join tag. Assume the hypotheses of Theorem 2.1 and those of the recursive wallet's Lemma 3.1, with extraction in the presence of the members' devices. Let any hosts see $\mathsf{vr}$, the requests and the replies. In (b) and (d), take the notes of positive value in mined plans. Assume there that each payee's address came from an honest device, that the members compared its fingerprint, and that the KEM does not fail. All parts hold barring the accidents in short fields that Section 9 of the recursive wallet lists.

(a) It takes $t-f$ honest approvals of the txid to spend, and the fee stays within the approved cap. It takes as many to void a payment, so long as its inputs remain on the chain, the consensus branch is unchanged, and the coordinator can prove again on the terms of clause (ii) of that lemma. The claim on voiding has the exclusions of its clauses (i) and (ii).

(b) Change, outputs to the account itself and payments numbered 0 are recoverable. Other payments are recoverable after a late opening, which takes $t$ approvals.

(c) Take a host that runs honest code on a file that only honest code wrote. If the anchors that it takes from servers and its block digests are true, including the digests that it already holds, then each note that it credits is a mined and recoverable note of the account, with the value and text displayed and a nonce of its own. A note that it displays as spent is spent.

(d) Suppose also that (N⁺) holds, and that wallet's hypothesis (V): whatever two servers agree on is true, and forks are shallow. Suppose that no address is given to a second payer, and that the coordinator runs honest code on a private file that no earlier host wrote. Then all notes of its plans are recoverable, and a plan that it never lent is mined only at the fee of a released version.

*Proof.* By Theorem 2.1(a), all but $`f<t`$ seats of $R$ hold honest keys, and Sign follows Section 5 of the recursive wallet on the whole bundle. So any $t$ seats include one that signs only in such a run. This is that wallet's hypothesis (Dev), and gives its ledger facts L1–L5. These facts, its Lemma 9.1 and its Theorem 9.3(a) use only the binding of hashes, Merkle paths and signatures, so they hold against hosts and members who know $\mathsf{vr}$.

(a) As in the derivation of L4, $t$ distinct seats of $R$ signed the message of a mined spend, and at least $t-f$ of them are honest. Each honest one ran Sign on that txid under this $\mathsf{avk}$. The txid fixes the last descriptor and so the cap, which the action statement enforces.

A plan from Sign has no transparent input and no public expiry. By clause (i) of Lemma 3.1, a version whose anchor is on the chain fails only after its date, on a new branch, or once the chain has spent one of its inputs. If a fork removes the anchor, or the version's epoch passes before the plan's last one, clause (ii) gives a new version from the same replies. That leaves a spend of an input, which takes $t-f$ honest approvals.

(b) This is Theorem 9.3(a). The channel key depends on $\mathsf{ovk}$, which $R$ gives, and a late opening is a payment from the account.

(c) By rule B2 and the tests of Sync (Sections 4 and 7 of the recursive wallet), the host displays a credit only if a path puts the note's leaf under the anchor, ties put its entry and the opener of its key in mined bodies, and the entry recomputes the leaf on one of the account's addresses. The anchors are true, and true digests give true head words, so the leaf, the entry and the opener are on the chain (L2). These are the tests of Rec. The leaf opens in one way only, which fixes the address, the value and the text, and by L1 no other note has its nonce. A spend is displayed on a path to one of the note's nullifiers, which only its spend can publish (L5 and that wallet's Lemma 4.1).

(d) This is Theorem 9.3(b), through Lemma 9.2. For plans that are not lent, (N⁺) gives (N) and the fee. Lemma 9.2 uses (V) for lent plans, and for the rows that a server shows when someone malicious holds $\mathsf{vr}$. The coordinator counts a row read from a server only if it shows one of the account's nullifiers, and it learns of a channel's first note only from its own file. ∎

In (b), the account finds its notes by the recursive wallet's Scan from $R$, which [reads](../../code/wallets/file-keeping-wallet/light_wallet_reads.out) 15 GB per year of chain at ten payments per second.

Malicious members can still be a nuisance. They can stall, or force the wallet to scan in the clear. They can plant false *state posts*, the encrypted backups that the recursive wallet keeps on chain, and so spoil a quick restore. A state post, a void and a late re-proof each take $t$ approvals, and a spend by a second coordinator is treated as a loss of files. The recursive wallet's bounds on waiting and its results on privacy are for a single owner. Each approval that they count becomes a wait for $t$ members, and whether they extend to malicious members is open.

### Paying twice

To *pay twice* is to settle one debt with two valid payments. In our design a malicious coordinator can arrange this even when every honest member keeps careful count. Suppose that the 2-of-3 account's coordinator belongs to Carol, who is corrupt. It prepares two payments of one invoice, from different notes, and asks Alice to approve one and Bob the other. Each approves the invoice once, and Carol's signature completes both payments.

**Proposition 2.3 (paying twice).** Take the hypotheses of Theorem 2.2(a). Suppose that each honest member approves a given debt only once, and that the account has two disjoint sets of notes that each cover it. A malicious coordinator, or any holder of $R$ posing as one, can have the debt paid twice with the help of the $f$ corrupt members if and only if $n-f\ge 2(t-f)$.

*Proof.* By Theorem 2.2(a) each payment needs $t-f$ honest approvals, and with the corrupt members' signatures that many suffice. The $n-f$ honest members contain two disjoint sets of that size exactly when the inequality holds. ∎

[A script](../../code/wallets/wallet-options/shared-accounts/double_payment.py) checks this on small accounts. The members could prevent it by comparing the name of an input, since two payments that share an input cannot both be mined. The screen in Section 5 of the recursive wallet shows no such name. And members who keep no count of debts, or who believe a coordinator's "this is a retry", can pay twice at any $t$ and $n$.

### Posted approvals on the flat design

On the flat design, checking $t$ signatures is expensive. Custody must not show, so every payment's proof would need room for them, even a single owner's. Each further signature [adds](../../code/wallets/wallet-options/shared-accounts/seat_prices.out) about 230 kB to every upload with SLH-DSA-128f, or 19, 37 and 38 kB with ML-DSA-44, -65 and -87. The figures for ML-DSA give each signature the row blocks that [a program lays out](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.out) for one, in Section S6 of [the flat design's supplement](../systems/flat-ledger-theorems-details.md).

But the ledger already checks one signature in every payment. So let each of the other signers make a small payment of their own, which leaves in the note tree a valueless leaf saying "this key approved the transaction $m$". The shared account's payment then proves one signature and $t-1$ Merkle paths, and paths are cheap. By the same script, room for four of them, enough for $t\le 5$, fits in the table of a proof with SLH-DSA-128f and adds 0.3 kB to every upload. The ledger must choose this variant of its relation at genesis.

In the notation of [the flat design](../systems/flat-ledger-theorems.md), $h^{\mathsf{t}}(y,y';\iota)$ hashes two 64-byte words and an integer in the domain $\mathsf{t}$. Notes belong to a *key digest* $kd$. A plan has a name $a$ and a txid $m$, and $hk$ is a key derived from the view root. The device's call *Approve* recomputes a payment, tests it, shows it to the user, and logs and signs it. An unused output is a *filler*, of value 0. The ledger has an identifier $pid$, and its *branch* names the rules in force and the *types*, or shapes of proof, that a payment may use. Each proof encrypts its signature as $ct$, under a key $k$ that anyone who can open one of the input notes can recover. That is how the security reduction gets hold of a forged signature. The ciphertext and a nonce $\nu$ are *ports*, values that a payment's proof shares with the block's proof, off chain.

**The account.** Setup is as before, with the view root $vr=G(R)$ under the design's random oracle $G$. The entry in seat $p$ is $(kd_p,part_p)$, where $kd_p$ is the key digest of a single-owner account. The shared account's key digest is

```math
kd=h^{\mathsf{kd}}(vw,h^{\mathsf{po}}(rt',hv;t)),
```

where $vw$ is the hash of a fixed pad in a domain of its own, and $rt'$ is the Merkle root over the $kd_p$, in a tree of depth four whose empty places hold $vw$. (An empty place can then count as a seat only if some witness computes $vw$ by a call under $\mathsf{kd}$, which is a collision.) The second word of the call $\mathsf{kd}$, which the flat design reserves for upgrades, thus says what kind of account this is. For any other account, the device sets that word to a hash of the account's public key, again in a domain of its own. Every type of payment has $r$ *slots* for other seats' leaves, where $r$ may never decrease, and we require $t\le r+1$.

**Purses.** The account on $kd_p$ is the *purse* of the member in seat $p$. The device shows it as a separate kind of account. Its fingerprints never count as good for the shared account, and notes sent to it never count as kept. A device makes an approval leaf only from its purse, in a plan that spends at least one note and has no transparent input. (A plan has a fixed number of inputs, and those that spend no note are *dummies*.)

**Carriers.** In any payment, let $kd_1$ be the key digest that the witness computes from the signer's key. A hidden bit makes the payment a *carrier*. If its name is $a$, its output 1 then has value 0 and is the *approval leaf*, the first $\omega$ bytes of

```math
h^{\mathsf{ap}}(h^{\mathsf{aq}}(ka\Vert m,kd_1),\ a\Vert 1\Vert pid;\ \text{branch}).
```

Here $m$ is the shared account's txid, and an honest device takes $ka=G(hk,m,p)$. Every payment has one more port, which for a carrier is $k\oplus h^{\mathsf{w3}}(ka,\nu)$ and is otherwise free. So whoever knows $ka$ can decrypt the carrier's signature. One approval covers both $m$ and the carrier, which must name one branch. The device recomputes the shared account's payment, and so $m$, from its request under $R$, runs the tests of Approve on it, shows it to the user, logs it and derives $ka$. It then runs Approve on the carrier from the purse, with the approval leaf as output 1, and so logs and signs the carrier too.

**The shared payment.** A second hidden bit says that the real inputs belong to a shared account. If it is 0, their $kd$ is $kd_1$. If it is 1, the witness opens their $kd$ through the call $\mathsf{po}$, with $1\le t\le r+1$, and $kd_1$ is the leaf at some seat $p_1$ under $rt'$. For $t-1$ seats $p\ne p_1$, in increasing order, it opens $kd_p$ under $rt'$ and has a path in the note tree from an approval leaf on $kd_p$, this payment's $m$ and its branch. Its $ct$ encrypts the triple $(p,ka,a)$ for each of these leaves, along with the signature.

Theorem A of [the flat design](../systems/flat-ledger-theorems.md) gives supply integrity, meaning that no value is created. It also rules out theft, undelivered payments and *freezing*, in which an approved payment on unspent notes cannot be proved or is refused by validators. Its game keeps a log of what each device approved, and lets the adversary have seeds revealed. For a shared account the adversary names the roster $R$ along with a note. Call a seat *lost* if its seed was revealed or its key belongs to none of the game's devices.

**Theorem 2.4 (posted approvals).** Take the hypotheses of Theorem A, with circuits that are correct for the changed relation. Then Theorem A holds for this variant, with three changes.

- Theft from a shared account means a spend, in slot $i$ of a version with txid $m$, for which fewer than $t$ seats are lost or have a log entry with that $m$ and that note as input $i$.
- The term $`UJ\,\mathsf{del}`$ for delivery failures, with $U$ accounts of $J$ addresses each, becomes $`TJ\,\mathsf{del}`$ for the running time $T$. Fixing a shared account as the victim in advance does not lower it.
- For freezing, fewer than $t$ seats are lost, the device of one seat approved the request and signed its txid, and the devices of $t-1$ other seats approved carriers for it, on its branch, that lie under the anchor. No seat's log has one of the request's inputs in an entry whose txid is mined.

*Proof.* We follow the proof of Theorem A, with its steps (i)–(iv) and its events. The clear calls now include those that compute $kd$ from a named roster, and those of devices on shared requests and carriers.

*Supply, doubling and deviation.* An approval leaf hashes $a$ and the output's index, as a note does. So two equal leaves come from one plan, and step (iii) stands. A call under $\mathsf{ap}$ cannot equal one under $\mathsf{cm}$, so no input or opening is an approval leaf, and step (i) stands. The leaf has value 0 in the balance. Steps (ii) and (iv) do not read $kd$. This gives the first bound.

*Forge* can still be decided in one pass, without any witness. The fields of the stolen note give the key $`k^{*}`$ from the ports. That decrypts the signature $`\sigma^{*}`$ and each pair $(ka,a)$. By steps (ii) and (iii) at most one mined version is named $a$, and its ports give its signature. Forge is the event that one of these signatures verifies under an unrevealed key of the game, on the txid of its version, which that key never signed. The forger guesses the key, as before.

*Theft.* Take first a single-owner account or a purse. The second word of its call $\mathsf{kd}$ is not a value of $\mathsf{po}$, so the witness has the bit 0. Every txid that its device signs is logged with its own request, a carrier's included, so the original argument applies. For a shared account, $vw$ is not the hash of a key, so the witness has the bit 1 and opens $t$ and $rt'$ as $R$ does. Its $t$ seats are distinct, so in a theft one of them, $p$, is not lost and has no such log entry.

Suppose first that $p=p_1$. Outside Forge the device signed $m$, so it logged a request with that txid, whose inputs are those of the version by step (ii). This is the missing entry. Otherwise, as in step (i), the seat's leaf is really in the tree, and the witness of the version that made it has the same calls $\mathsf{ap}$ and $\mathsf{aq}$. So that version is named $a$, is a carrier with $kd_1=kd_p$ and this $ka$, and holds the signature that we decrypted. Outside Forge, the device signed the carrier's txid, and by step (ii) it computed this very output. Notes and fillers are calls under $\mathsf{cm}$, so it built an approval leaf on $m$, and logged a request with txid $m$. Step (ii) again gives the missing entry.

*Delivery.* A shared account's KEM keys come from $G(R)$, and corrupt members choose their parts after seeing the others. Each query to $G$ gives at most one candidate for $vr$, whose keys are uniform. So Miss is a sum over at most $T$ view roots where it was over $U$. A carrier's entry for output 1 is a filler, which nobody has to find.

*Freezing.* Test Forge at the first slot that shows a name of one of the inputs. Outside Forge, the argument for theft gives a seat that is not lost and has logged that input under a mined txid, which is excluded. So the notes are unspent. The carriers' devices took $ka=G(hk,m,p)$ and the request's branch. So from $R$ and $m$ the host derives each $ka$, finds the carrier by trying the names of mined versions, and completes the witness. The rest is unchanged. ∎

[A model on witnesses](../../code/wallets/wallet-options/shared-accounts/posted_approvals.py) runs these rules and the reduction against fourteen attacks.

The term for delivery is quadratic in the running time. Since $`\mathsf{del}=T\,\mathsf{cor}`$, for the KEM's failure rate $\mathsf{cor}$, it is $`JT^2\,\mathsf{cor}`$. At the rates that FIPS 203 estimates, and with $J=1$, it [reaches 1/2](../../code/wallets/wallet-options/cut-kem/bound_terms.out) at $T=2^{81.9}$ for ML-KEM-768 and $2^{86.9}$ for ML-KEM-1024. So the bound on undelivered payments gives out well below the $2^{112}$ of Theorem A's first bound.

The cost now falls on those who use the option. Each attempt takes $t-1$ more payments, each with a fee and an upload (0.64–0.84 MB with SLH-DSA-128f), and a wait until they are deep enough to lie under an anchor. As in the flat design, freezing concerns the next block only, and whoever holds a request can race to file the name of one of its dummies first. Here every member can, since all know $hk$, and the host must then prove the payment again with other dummies. Members whose purses are empty cannot sweep the account. A type of payment for that case is an open problem, and so is privacy. The theorem is for the flat design's original ledger, and does not cover the flat wallet's changes to it.

### Hiding custody on the recursive design

To outsiders, a shared account differs from a single one in three places: how $\mathsf{vr}$ is derived, what $\mathsf{avk}$ hashes, and the witness for authorization. None of them shows in what the coordinator sends out, if it sends at the same times.

Consider two worlds, in each of which an honest host runs the recursive wallet and never lends. In one of its accounts the worlds differ, with any two policies among a single owner and $t$ of $n$ members, all honest. The adversary plays miners, servers, payers and payees, and chooses the user's requests and instructions, none with a transparent input. It may be given the account's $\mathsf{ik}$, $\mathsf{ovk}$, change key and nullifier keys. It sees no copy of the roster or of an entry: neither the setup, nor the devices' screens, stores, requests and replies, nor the files of the host or of any member's host. In both worlds, requests are approved or refused alike, and the host acts at the same times.

**Theorem 2.5 (custody).** Suppose that $H$ is a PRF when any one word is secret, as the recursive design assumes, with advantage $\mathsf{prf}$ for one key, and that signatures are perfectly correct. Suppose that the host's releases can be simulated from their statements, with error $\varepsilon_Z$ over a run. Let $J$ bound the number of plans, and the number of blinds $\beta$ that the host evaluates, for address indices and for slots of plans together. Then the adversary tells the worlds apart with advantage at most $2\varepsilon_Z+2(J+5)\mathsf{prf}+2J^22^{-256}$.

*Proof.* We take each world to one game that does not read the policy.

1. Simulate each release. The host still tests the witness of its action statements, and an authorization witness from honest devices is always valid. Devices accept what an honest host asks, unless the user refuses. So signatures and signing keys are no longer needed.
2. Make $\mathsf{vr}$ uniform. For a single owner it is a PRF output under a key that descends from the seed in two steps. For a shared account, one member's part is a PRF output under their seed, and in what the adversary sees it enters only $\mathsf{vr}=H(R)$, as a secret word. Either way this takes at most three hops.
3. Replace the hash under $\mathsf{vr}$ by a random function. Now $\mathsf{ik}$, $\mathsf{ovk}$, the change key, the host's key $\mathsf{hk}$, $\mathsf{hv}$, and each address's blind $\beta$ and nullifier key are independent and uniform.
4. The word $\mathsf{avk}$ is still read in two places. A plan's random values are hashes of a request that holds it, under $\mathsf{hk}$, which nothing else reads. Replace that function too. Its points differ unless a fresh word $\zeta$ repeats, so its values no longer depend on $\mathsf{avk}$. They include the blinds $\beta$ of slots that spend nothing.
5. The other place is $\mathsf{ak}=H(\mathsf{avk},\beta)$. After step 1 each $\beta$ is read only there, or in a request as an argument of the function just replaced, where its name can stand for it. So each $\mathsf{ak}$ becomes uniform, at one hop per blind, unless two blinds are equal.

The host now computes everything that it sends from uniform values and from what the adversary sent, by the same code in both worlds. Validators never read a secret, so each hop is a reduction that runs the adversary once. Steps 2 to 4 take at most five hops, and the last term pays for equal words $\zeta$ and equal blinds. ∎

Theorem 12(c) of [the page on what a recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md) gives such a simulation, for a uniform trapdoor constant and up to the failure of inner steps. The theorem needs no extraction, since it compares two runs of one wallet and says nothing of what that wallet leaks. Its condition on time is a real one. Collecting $t$ replies and proving $t$ signatures takes longer, so delays, lapsed payments and skipped posts can show custody. So can the traffic between members, and several wallets that watch one account.

Separate accounts that fund one bundle together are the subject of [another page](co-funded-bundles.md).

## 3. Proving before signing, from a stock of keys

In Tachyon a payment's signature sits beside its proof, so [signing and proving can run in either order](../../goals.md#r6). A wallet can prove while the user is still reading the device's screen, and send the moment they approve. The recursive design cannot. Its signature is checked inside the proof, because a signature in public, under the account's long-lived key, would link all of the account's payments.

A public signature links nothing if its key is seen only once. So let the device derive a batch of 32 fresh keys ahead of time, put them in a Merkle tree, and sign the root with its long-lived key. The host keeps this *certificate* and the tree's leaves in its files, as a *stock*. To pay, it picks an unused leaf and proves "my account certified the key in this leaf", which needs nothing more from the device. When the user approves, the device signs the txid under that key. This *outer signature* travels beside the proof.

It does not travel as far as the chain. On the recursive design, strangers merge the proofs of payments in the mempool, and a miner turns the result into one block proof. The first of them to take up a payment also proves that its outer signature verifies, and the block can then leave the signature out.

Two more choices make the stock safe to keep in files. The outer keys belong to a many-time scheme, although each is meant to be used once. A rolled-back host that reuses a key then links two payments, but lets nobody forge. And a host with no stock can still take the *direct route*, proving a signature on the txid as it always did. It attaches a dummy outer signature, so that the payment looks like one on the *stocked route*.

Handing out keys in batches is a familiar way to avoid linking. [Barreto, Ricardini, Simplicio and Patil](https://eprint.iacr.org/2018/1247) issue batches of post-quantum pseudonym certificates to vehicles, and [Bormann and Lehmann](https://eprint.iacr.org/2026/330) compare the batch-issued credentials of identity wallets with anonymous credentials. Closest to our setting, [Kudinov and Nick](https://eprint.iacr.org/2025/2203) suggest that a hardware wallet hand its host a pool of hash-based public keys.

### The construction

The *outer signer* $\mathsf{SIG}$ can be any deterministic many-time signature scheme. Its keys may be *dated*, so that they expire. Every bundle already has a hidden last epoch $`e_{\max}`$. We cut the epochs into *windows* of length $P$, and a key serves only bundles in its own window $`\omega=\lfloor e_{\max}/P\rfloor`$. Dated keys have $P=8$, about four weeks, and undated keys have $P=2^{64}$. An identifier $\mathsf{cid}$ hashes $P$, the batch size $N=32$, the name of $\mathsf{SIG}$ and that of the consensus branch, which is never reused.

**The bundle.** A bundle commits to its outer key $\mathsf{vk}$ through the digest $\mathsf{kd}=H(s,\mathsf{cid},\mathsf{vk})$, where $s$ is a blinding value. To add no bytes on chain, we fold this digest into the first descriptor. If $D^\circ_j$ is the descriptor of [the unchanged design](../systems/recursive-design.md), the new descriptors are

```math
D_0=H(\mathsf{kd},D^\circ_0),\qquad D_j=H(0,D^\circ_j)\quad\text{for }j>0.
```

Everything that reads a descriptor, the txid included, now reads the new one. The plan's randomness does not depend on $\mathsf{kd}$.

**The outer signature** is the tuple $(D^\circ_0,s,\mathsf{vk},\mathsf{sig})$. It is valid if its first three parts open $D_0$, and $\mathsf{sig}$ signs $H(\text{txid})$ under $\mathsf{vk}$. Mempools check it directly. For a block, validators compute a list of the statements that the block proof must prove, and after each bundle's entry they now add $(\text{txid},D_0,\mathsf{cid})$. This stands for the statement that a valid outer signature exists.

**The authorization statement** of every group gains $D_0$ as a public input, which validators take from the body, and opens it to $\mathsf{kd}$. It counts a seat if that seat's long-lived key signed either of two things.

- On the direct route, the key signed the unchanged design's message, which covers the txid.
- On the stocked route, it signed a certificate's message $H(\mathsf{avk},\mathsf{cid},r)$, and the leaf $H(\mathsf{kd},\omega,\mathsf{salt})$ lies exactly five steps under the root $r$.

The statement already opens $\mathsf{rk}$, the part of a descriptor that commits to the group's keys under a blinding value $\gamma$. With dated keys we move $`e_{\max}`$ into $\mathsf{rk}$, and each group's statement reads $\omega$ from there. We call the step that proves this statement the *link*, since it ties the outer key to the account.

**The device** derives each outer key from a *name*

```math
x=(\mathsf{cid},\ \text{firmware digest},\ \mathsf{avk},\ \text{its own key leaf},\ b,\ \omega,\ i),
```

where $b$ names the batch and $i$ is the index within it. With $\mathsf{sq}$ a new secret derived from the seed, it computes $(\xi,s,\mathsf{salt})=F(\mathsf{sq};x)$, and generates the key pair from $\xi$. We write $`\mathsf{vk}_x`$ and $`\mathsf{kd}_x`$ for the resulting key and digest. The device has two new calls.

- **Refill** follows an approval whose screen mentions it. The device builds $r$ from keys that it derives itself, and sends the certificate and every pair $(\mathsf{kd},\mathsf{salt})$.
- **A stocked approval** on the name $x$ runs the recursive design's checks on the whole bundle, builds the outputs and the memo, and rules out one-time account keys, as Sign does in Section 2. The bundle must lie in the one window of $x$, whose end the screen shows. The reply is the outer signature.

**The host** follows five rules. They serve privacy and keep the stock full, and protection from theft rests on none of them. The recursive wallet's host hashes a plan's random values from its key $\mathsf{hk}$, which comes from the view root, a fresh word $\zeta$ and the request, and then drops $\zeta$.

- **H1.** Give each batch a fresh random name $b$ of 32 bytes, since it also serves as a key. For each plan, draw an unused leaf at random, and move it from the stock to the plan in a single write.
- **H2.** If there is no such leaf, take the direct route. Generate the dummy key and its $s$ from two more of the plan's random values, which stay with the plan's record.
- **H3.** *Mark* each use on chain. The memo's first entry for an input has a random tag of six bytes, and we set it to $F(\mathsf{hk};b,i,\mathsf{cm})$, where $\mathsf{cm}$ is the commitment of the first output. Discard the whole stock on seeing a mark that the files do not account for, or one for a leaf that they list as unused. Do the same after a known restore.
- **H4.** Release all kinds of payment in the same way, after the recursive wallet's tests. Once a plan is released, any new txid is a new plan, with fresh randomness.
- **H5.** Refill when fewer than $N/2$ keys remain, and for a new window, branch or firmware.

The mark is not circular, since no output's commitment reads an input's tag. The recursive wallet's results on funds hold for any value of an input's tag, so the mark does not affect them. For privacy, Theorem 3.5 makes the marks uniform.

### What it guarantees

We assume that devices are free of faults, that a firmware digest identifies its build, and that all builds compute the hash signer bit for bit alike. We assume extraction for the changed circuits, with error $\varepsilon_X$, even from provers who can make every call of the devices, and witness indistinguishability, with error $\varepsilon_W$ for each released proof. The recursive design's Lean theorems and hiding proofs are for the unchanged circuits. As in that design, $H$ is a PRF when any one word is secret, with advantage $\mathsf{prf}$ for one key.

There are $U$ honest long-lived keys and $L$ released proofs, and honest devices derive $M$ outer keys, one for each name in a refill or a stocked approval. *Bad* is the event that the tag by which a device knows its account is forged, or that the hash calls of the game and the extracted witnesses include a collision or a preimage that the recursive design assumes nobody finds.

The first theorem concerns our requirement that no key weaken with use.

**Theorem 3.1 (no count).** No key that this option adds needs a count of its uses. Whatever requests a device and its clones receive, each outer key signs only as the signing oracle of $\mathsf{SIG}$ would, and a refill is one more message for the long-lived key.

*Proof.* A name fixes its outer key, and the reply to a stocked approval is the signature of a many-time scheme on $H(\text{txid})$. A different key generator, parameter or build gives a different name, and so an unrelated key. Certificates' messages have a domain of their own. ∎

So no single key wears out. But each refill adds 32 keys, and a forgery under any of them is a theft, so the next bound grows with $M$. We price that growth under *What it costs*.

**Theorem 3.2 (spend authority).** Let the adversary control all hosts and files, and obtain refills at will. In any mined spend from an honest account with threshold $t$, there are $t$ seats that are each corrupt or approved the txid. This fails with probability at most the sum of $\varepsilon_X$, $2U\,\mathsf{prf}$, and the probabilities of Bad and of a forgery under one of the $U$ long-lived keys or the $M$ outer keys.

*Proof.* Validators compute every entry of the block's list themselves, and recursive steps keep true lists true. So we can extract witnesses for the action, the authorization and the outer signature. The action's witness opens the nullifier to a key $\mathsf{ak}$ under $\mathsf{rk}$, so the authorization is for this account's $\mathsf{avk}$, and counts $t$ of its seats. Suppose that one of them is honest and did not approve.

If that seat counts by the direct route, its signature is a forgery. Otherwise, unless the certificate is forged, the seat's device built $r$ for this $\mathsf{avk}$ and $\mathsf{cid}$. The fixed depth and domain separation then give $`\mathsf{kd}=\mathsf{kd}_x`$ for one of that device's names $x$. The link and the outer signature have the same public $D_0$. Both $D_0$ and $\mathsf{kd}$ open in only one way, so the outer signature verifies under $`\mathsf{vk}_x`$, on this txid. Either it is a forgery, or it came from a stocked approval on $x$. But that approval rebuilt every $D_j$ under $\mathsf{avk}$, so the seat did approve.

To reach the two forgery games, make the values derived from each seed independent and uniform, and then replace each $F(\mathsf{sq};\cdot)$ by a random function. The reduction to either signer runs the other one itself. ∎

[A search on a symbolic model](../../code/wallets/wallet-options/either-order/authority.py) finds no theft under these rules, and finds one if only the first group's link reads $D_0$. A bundle has only one outer signature, so one member of a shared account can use it.

**Corollary 3.3 (shared accounts).** Spend authority holds when $t-1$ seats sign directly and the top seat, the last of the $t$ in the proof, certifies $\mathsf{kd}$.

*Proof.* Each honest seat either signed, or certified a key of its own, whose outer signature implies its approval. Every group's link reads the one outer key under $D_0$, just as for a single owner. ∎

Only that last approval can come after proving. The txid depends on the last member's key, so if they drop out, the other $t-1$ must approve again.

**Theorem 3.4 (either order).** Take a single-owner account, a correct $\mathsf{SIG}$ and complete circuits.

(a) On the stocked route, none of the wallet's proving steps reads the reply.

(b) Raising the fee within its cap, lifting, and proving again on the same branch need no new approval. Proving again is on the terms of clause (ii) of the recursive wallet's Lemma 3.1: the host still holds the plan's openings and signatures, the inputs are unspent, the epoch is at most $e_{\max}$, and the cap on reads of epoch trees is kept.

(c) A note that the unchanged design lets its owner spend from the seed and the chain can still be spent so, whatever has become of the stock.

(d) Given witnesses of the changed action statements, and barring Bad, no value is created, no note is spent twice and no nonce repeats.

*Proof.* (a) The plan's randomness does not depend on $\mathsf{kd}$, which the host reads from its stock. The descriptors, the memo and the txid are functions of the request, $\mathsf{avk}$ and $\mathsf{vr}$, which the host computes as the device will. The action statements' witnesses gain only $\mathsf{kd}$. The link's witness consists of the openings of $D_j$ and $D_0$, the account's policy, the certificate, the salt and the leaf's path.

(b) The txid leaves out the anchor, the epoch, the fee and the fee note. So the outer signature, the statement $(\text{txid},D_0,\mathsf{cid})$ and the link stay true. A higher fee changes only the value of the fee note, and the action statement accepts any fee within the cap that the last descriptor fixes. At a new anchor above the inputs' blocks, the action statements are proved again from the same openings, with new paths and gaps, as in that clause. A lift reads no witness.

(c) Take the plan by which the unchanged design spends the note. The host adds a dummy key by H2, and computes the new descriptors. The device signs on the direct route, which reads no stock and accepts any $\mathsf{kd}$. The host signs under the dummy key itself, so the statement $(\text{txid},D_0,\mathsf{cid})$ is true and has a witness that travels with the payment.

(d) These are the claims of Theorem 1 of [the base ledger](../systems/hash-signature-ledger.md), which uses no witness of a signature statement. Its proof reads descriptors in two ways. A descriptor fixes its opening (Lemma 2(c) there), and its domain differs from that of the other nonces (Lemma 4). The new $D_j$ is a hash, in a domain of its own, of a word and $D^\circ_j$, so it fixes $D^\circ_j$. That fixes $\mathsf{rk}$, which the action statement opens, and with it $e_{\max}$. Both facts therefore stand. ∎

The mempool sees every outer signature, so these must say nothing about the account or its route. The next theorem leaves out timing. It also assumes what H4 aims at, that the two routes release the same versions in the same circumstances.

**Theorem 3.5 (the route stays hidden).** Let $\mathsf{SIG}$ be any signer whose keys and signatures have the same distribution on every device and host. Take the payments of honest hosts whose files, words $\zeta$, requests and refills the adversary does not see. It may hold the viewing keys and the witnesses of the action statements. Before each plan is made, it says whether it will see the link's witness, and we ask about the payments whose witnesses it does not see.

(a) The view of the mempool and the chain is within $L\varepsilon_W+(2U+2M+L)\mathsf{prf}+(M+L)^22^{-256}$ of one in which these payments all take the direct route, with uniform marks and an independent fresh key for each name and each dummy. In that view the distribution of an outer key depends on neither the route nor the account, and a key repeats only if a name or a plan does, or if two independent runs of key generation give the same key.

(b) An observer who sees only the bodies on chain, with or without the viewing keys, sees each $D_0$ as uniform and independent of $\mathsf{kd}$, at a further cost of $3L\,\mathsf{prf}$.

*Proof.* (a) Replace each link in question by a proof for the direct route, with a signature that the reduction makes under the long-lived key. The circuit and the public inputs are the same, and that route accepts any $\mathsf{kd}$. The remaining steps are PRF hops on keys that no witness holds, so all proofs can still be made.

Make each $\mathsf{sq}$ uniform, and then $F(\mathsf{sq};\cdot)$ random. Names with different $(b,i)$ differ, barring equal batch names, so each name has an independent $(\xi,s,\mathsf{salt})$. The salt of a payment in question now enters only its leaf, which may appear as a sibling in a witness that is shown. Make these leaves uniform. Next make each plan's random values uniform, as outputs under its $\zeta$. This gives the dummy keys, and the tags that direct payments have in place of marks. Last, $b$ now enters only the marks, so these become uniform too, one for each $(i,\mathsf{cm})$.

(b) Without the action's witness and the proofs, the blinding value $\gamma$ of the first group enters only $\mathsf{rk}$. That enters only $D^\circ_0$, which without the outer signature enters only $D_0$. Three hops make them uniform in turn. ∎

[A model of the two routes](../../code/wallets/wallet-options/either-order/route_hiding.py) tests the assumption on releases, and shows how rules that treat the routes differently break it. Part (b) leaves out block proofs because they are not masked, so they may reveal something of the outer signatures that they prove.

The theorem gives each name one key, so a name that is used twice does show in the mempool. That takes an old or cloned copy of the files.

**Theorem 3.6 (repeated keys).** Barring equal batch names, a host whose files are intact, or that crashes or is wiped, never uses a name for two plans. Suppose that a rolled-back or cloned host has $\nu$ leaves to draw from, of which $\nu'$ were drawn elsewhere. Then its next plan repeats a key with probability $\nu'/\nu$. If both payments are released, anyone who records the mempool can link them.

*Proof.* By H1, a leaf leaves the stock in the same write that gives it to a plan, a wiped host starts again from a fresh $b$, and the draw is uniform. ∎

By H3, the repeats stop once the host syncs with an honest server and sees the other copy's mark. But a dropped payment leaves no mark, so its key can repeat even after a resync, and a lying server can hide marks. The repeats can then run through the whole stock. [Two models](../../code/wallets/wallet-options/README.md) count them.

### Why date the keys

A certified outer key can approve any payment from the account. Suppose that a fault in the device, during an approval, lets someone sign under that key. If they also have its leaf and certificate, as the host, the link's prover or a copy of the files does, they can authorize spending everything.

Dates limit how long this lasts. Given extraction, and barring Bad and a forged certificate, a bundle on the stocked route cannot be mined once $\mathsf{cid}$ changes, because $`\mathsf{kd}_x`$ opens to only one $\mathsf{cid}$. Nor can it be mined after epoch $(\omega+1)P$, because its actions have an epoch $`e\le e_{\max}`$ and are mined by $e+1$. With dated keys the exposure lasts under 36 days, provided that users check the window's end on the screen. With undated keys it lasts until the key's branch ends, or until the funds are swept to a new $\mathsf{avk}$.

Such faults are known for hash-based signers. [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) show how to forge after a fault makes a one-time key sign two values. Against [our hash signer](../signing/recursive-hash-signer.md), one such fault brings the median cost of a forgery down to $2^{63}$ tries. Against [our shorter hash signer](../signing/stateless-hash-signer.md), a candidate for $\mathsf{SIG}$, it is $2^{54}$.

Two builds of our hash signer that compute different bits also make one-time keys sign twice, and do more harm than one fault. Once both have signed the same message, a forgery under the median key [takes](../signing/recursive-hash-signer.md#a-one-time-key-that-signs-twice) about $2^{57.7}$ hash calls. With more such messages that falls, to about $2^{42}$ at the key's limit. The unchanged design has this risk too, but here hash signatures stay in the host's files as certificates, where a forger may find them.

### What it costs

We price three outer signers: our shorter hash signer, and two lattice schemes selected by NIST. [A script](../../code/wallets/wallet-options/either-order/stock_prices.py) estimates the times from those measured for the unchanged design.

| | Unchanged design | Shorter hash signer | ML-DSA-87 | FN-DSA-1024 |
| --- | --- | --- | --- | --- |
| Proving before approval | 0.76 s (0.33 s) | 1.5 s (0.67 s) | the same | the same |
| Proving after approval | 0.76 s (0.33 s) | none | none | none |
| Added to each relayed payment | nothing | 16.8 kB | 7.3 kB | 3.1 kB |
| Time to reply | 5.6 s | 4.3 s | 1.3–1.4 s | 5.9–10.4 s |
| One refill | none | 9 s | 10 s | 150–290 s |
| Refills, per payment | none | 0.4–5.5 s | 0.5–6.5 s | 7–190 s |
| First merge of two payments | 1.6 s (0.7 s) | 2.3 s (1.4 s) | (2.0 s) | |
| Block proof for one payment | 1.1 s (0.6 s) | 1.9 s (0.9–1.0 s) | (1.2–1.3 s) | |
| Block proof for 75, per payment | 76 ms (50 ms) | 108 ms (88 ms) | (340 ms) | |

**Proving.** The link checks a hash signature and a short path whatever $\mathsf{SIG}$ is, so it takes one [recursive step](../systems/build-timings.md). The shorter hash signer takes 1,348 hash calls to verify, and a child proof takes 3,118 (1,824). So a step with one child has room for two outer signatures (one), and in a wide merge we scale the time by the calls. ML-DSA-87 is checked as in form X of [our page on that signer](../signing/stock-mldsa-proof.md), by a separate proof for each signature that also proves the expansion of the public key. It [takes](../../code/signing/stock-mldsa-proof/cycle/times.out) 0.21 s in the 81 kB variant. Form Y, which only hashes the expanded key, would shorten that proof to 0.10 s.

**The device.** Its times come from the cycles of our firmware on an emulated Cortex-M4, for [the hash signer](../../code/signing/recursive-hash-signer/device_wallet.out), [the shorter one](../../code/signing/stateless-hash-signer/device.out) and [ML-DSA-87](../../code/signing/stock-mldsa-proof/device/run.out). They are for two passes, at 64 MHz with a margin of 12%, as for the unchanged design. Slow flash multiplies them by 1.4 to 1.6, and so turns the 5.6 s into at most 9 s. Rounded, these two are our usual range of 6–9 s. A reply adds one outer key generation to the checks and the signature, and a refill is 32 key generations and one hash signature. For FN-DSA (Falcon) we take the cycle counts of [Pornin](https://eprint.iacr.org/2025/123) on a Cortex-M4, at 64 MHz. Signing twice, as a check, takes 1.5 s. But a device that keeps only a seed must first regenerate the key, which takes 4.4 s on average, or 8.9 s if that too is done twice.

FN-DSA also needs special care. As $\mathsf{SIG}$ it must derive its randomness from the key and the message, and [Lin, Tibouchi, Yu and Zhang](https://eprint.iacr.org/2024/1709) show that such a signer can reveal its key if two runs on one input round differently. Its arithmetic must therefore be bit-exact.

The option buys freedom of order, and very little time. It saves 0.76 s of proving after approval, where our wallets wait 30 s or more before releasing anyway, to hide their timing. The outer key's generation gives back 0.1 s of that, and refills at least 0.4 s more. The quicker replies in the table come from changing the signature scheme, and not the order.

Meanwhile every payment pays, whichever route it takes. With the shorter hash signer, a payment's 128 kB proof travels as 145 kB. Merging proofs does not shrink the added bytes, which stay with each payment until it is mined. First merges and block proofs take 1.4 to 2 times as long with that signer, and 2 to 7 times as long with ML-DSA-87.

The cost of refills per payment depends on how many keys expire unused. In [a model of dated keys](../../code/wallets/wallet-options/either-order/dated_stock.py), with its own refill schedule, payments at random times, no firmware updates and a user who skips one refill in five, someone who pays daily needs 0.05 refills per payment, and someone who pays once a year needs 0.64. Those are the ends of the table's ranges.

Updates add to this, because new firmware changes every name. The next payment misses the stock, as do later ones until the user allows a refill. With an update every six months, 42% of payments in the model miss at 4 payments per year, 17% at 12, and 4% at 52.

The outer signer also sets the security. With an ideal hash and $2^{30}$ keys that each sign $2^{64}$ times, our forgery bound reaches 1 just below $2^{152}$ queries for [the hash signer](../signing/recursive-hash-signer.md), and just below $2^{127}$ for [the shorter one](../signing/stateless-hash-signer.md). Against quantum queries to the hash, the figures are just below $2^{75}$ and $2^{62.5}$. Stocks multiply the number of keys. By the shorter signer's Lemma 4, with its $X_2=2^{-229.2}$, the classical figure stays above $2^{126}$ up to $2^{40}$ keys, and falls to $2^{114.6}$ at $2^{64}$. The reductions to properties of a fixed hash guarantee less. A lattice signer has its stated level, less a factor $M$ for the number of keys.

There are smaller costs too. Whoever proves the link sees the txid, which must be fixed by then. And the outer signature is a public output of the device, through which malicious firmware could leak secrets.

## 4. Paying by token

A hash signature takes the device [6–9 s](../systems/recursive-design.md) and 29 kB, while revealing a secret that it committed to earlier takes almost nothing. Could a revealed secret stand in for the signature? The difficulty is that a secret says nothing about where the money goes. The host sees it first, and can attach it to another payment. We show that a protocol which leaves the payee free is a signature scheme in disguise, and then sketch one that fixes the payee before the secret is made.

### A free payee needs a signature

Suppose that some payment protocol lets the user pay anyone, and stops theft even when the payer's host and the payee's host collude. Then we can sign with it. To sign a message, hash it to an owner's key, and pay that owner. The transcript is the signature, and forging one means paying an owner whom the user never approved.

The lemma needs a few conditions on a *run* of the protocol, which may involve both parties' devices.

- The hosts compute all of the devices' inputs, and see all of their replies.
- A run costs nothing to simulate, and whether it is accepted depends only on the chain and the run.
- Each output has one owner $\mathsf{ak}$, which a public test on the run identifies. An honest payee's $\mathsf{ak}$ is a uniform 256-bit string, whatever the run's other inputs, and up to that test the payee's device uses only keys that are independent of $\mathsf{ak}$.

**Lemma 4.1 (payments give signatures).** Under these conditions, suppose that an adversary who controls both hosts, however many approvals it obtains, pays an owner that no approval named with probability at most $\varepsilon$. Then with a classical random oracle $G$, a run up to the public test, with a 256-bit string and the keys of the payee's host, is a signature in a scheme that is unforgeable under chosen messages. For any number $q$ of signatures and $Q$ of queries, counting the verifier's, a forger succeeds with probability at most $\varepsilon+2qQ2^{-256}+\mathsf{prf}$, where $\mathsf{prf}$ is the advantage against $F$.

*Proof.* The public key is a chain on which only the payer has funds, with the payer's viewing keys and tables. To sign $m$, compute a 256-bit $R=F(m)$ under a secret key, and let $\mathsf{ak}=G(\text{public key},R,m)$. The signature is $R$, the keys of a payee's host, and a run that pays a fixed $v>0$ to $\mathsf{ak}$. Devices keep no state, so every run can start from the same chain. The verifier replays the run, allowing no issuance and no outside input.

The reduction plays both hosts. To sign, it programs $G$ at that point to the key of an honest payee, and has the payment approved. The point was unread before, except with probability $qQ2^{-256}$. It programs all other points to owners of its own. None of those equals one of the $q$ approved owners, except with a further probability $qQ2^{-256}$. The reduction mines only the forgery, which then pays an owner that no approval named. ∎

If the payee's host credits a payment without its device, the run has no replies but the payer's. Let the verifier be the test that this host runs on syncing, and let $G$ supply all of the payee's keys, of which those from the device must look uniform. The bound then grows by the probability of a false credit.

The lemma gives no lower bound on size, but it does show the ways out: a clock, proof of work, a helper's secret, or a channel that bypasses the hosts. Or we can give up the free payee.

Hiding the secret from the host is not a way out. Consider a *sealed coin*, in which the device authenticates the payment with a tag, under a secret from a table that it signed in advance, and *seals* that secret by encrypting it to the payee. Validators cannot test the tag, and the next spend settles the matter: if the tag is right the coin is the payee's, and otherwise it returns to the payer. The seal keeps the secret only from those who cannot read the payee's mail. A malicious host that also holds the payee's decryption key, which is only a viewing key, keeps back the reply, opens the seal and tags a note of its own, and so takes the approved amount and the fee. One host may well serve both sides, as when a user moves all their funds to a new device. Even without that key, a host can post a wrong tag, so a mined payment need not be a paid one. The refund then needs the device to give up the secret, and a device with no clock must take the host's word that the secret can no longer pay.

A seal built from a random oracle alone is weaker still. If the honest parties are classical, the payee shares no secret with the others beforehand and everything passes through the host, the seal is a key agreement. By Theorem 3.1 of [Barak and Mahmoody](https://eprint.iacr.org/2008/032), a host with unlimited computation then opens it without the payee's key, nearly as often as the payee does, with a number of queries quadratic in those of the honest parties.

### A sketch of payee-bound tokens

Suppose that Alice buys coffee from Bob every day. During one ordinary signed payment, her device *installs* a *booklet* of secrets that is bound to Bob. Each secret, or *token*, means something like "pay Bob between 4.00 and 4.03, once". To approve a later coffee, the device shows that meaning and reveals the token. The host can do nothing with it except pay Bob about that much.

The hard word is "once", because the device cannot count and we want no new rule on the ledger. We keep the count in a note. Every bundle returns its unused fee in a *fee note*, which in the recursive wallet also holds the change. This note's nonce $\psi$ is the bundle's last descriptor. That descriptor commits to a blinding value $\gamma$, which we are free to derive from the account's booklets and their counters. So a fee note can carry this state at no cost in bytes. A payment by token must spend that note, and hand on the state in its own fee note, with the counter moved past the token. Since a note is spent only once, so is the token.

The sketch is for single-owner accounts on the recursive design. As in PayTree, by [Jutla and Yung](https://eprint.iacr.org/2012/010), one signature certifies a tree of hashes, and a payment reveals a preimage. PayTree extends PayWord, by [Rivest and Shamir](https://doi.org/10.1007/3-540-62494-5_6). There the signature covers a hash chain for a single merchant, as our booklet serves a single payee.

**Booklets.** A booklet's name $x$ is a hash of the following:

- $\mathsf{avk}$, and an identifier $\mathsf{cid}$ for the branch and $\mathsf{par}$;
- the $\rho$ of the bundle that installs it, and a position $`\pi<32`$;
- the payee's fingerprint and label;
- a last epoch $`Z\le e_{\max}+103`$, which is about a year ahead;
- a fee cap, and a grid of 512 ranges of value.

It has a token $y=F(\mathsf{sq};x,s,I)$ for each of 8 *slots* $s$ and each range $I$, and each slot can pay once. The leaves $H(H(y),s,I)$ form a tree of depth twelve with root $r$. A leaf hashes the two ends of $I$, since the authorization statement does not see the grid. With $\mathsf{pk}$ the payee's key and $K$ the channel key, the booklet's digest is

```math
\mathsf{bk}=H(\mathsf{cid},Z,\mathsf{cap},\mathsf{pk},K,r).
```

**State.** The state is a tree $\Gamma$ of 32 digests $\mathsf{bk}$, and 32 counters $\mathsf{cnt}$. With $\eta$ one of the plan's random values, the last group's blinding value is $\gamma=H(\eta,H(\Gamma,\mathsf{cnt}))$. We write $(\Gamma',\mathsf{cnt}')$ for the state before a payment.

**A signed approval** may carry the state forward. For that, one spend's $\psi$ must open to $(\Gamma',\mathsf{cnt}')$ under this $\mathsf{avk}$, and the host must supply the device's tag $F(\mathsf{sq};\Gamma')$. Otherwise the old state is zero. The approval may also install a booklet for a payee on the screen, with $`\mathsf{cnt}_\pi=0`$. No other counter may fall. The device outputs the tag for the new $\Gamma$.

**A token approval** checks $\mathsf{cid}$, and that the range's relative width is at most $2^{-7}$. It shows the fingerprint, the range, the fee cap and $Z$, and outputs $y$ with its path.

**The authorization statement** gains a hidden route for $t=1$, which requires the following.

- The bundle has one group, one spend and one output, no transparent part and no public expiry.
- The spend's $\psi$ opens to $(\Gamma',\mathsf{cnt}')$ under this $\mathsf{avk}$. No tag is needed.
- $\Gamma=\Gamma'$, no counter falls, and $`\mathsf{cnt}'_\pi\le s<\mathsf{cnt}_\pi`$.
- Position $\pi$ holds a $\mathsf{bk}$ for this branch, and the token's leaf lies under its $r$.
- The value, the fee cap and $`e_{\max}`$ are within the token's limits.
- The output, the fee note and the memo are those that the recursive wallet's device would build for a later payment on the channel, with no text.

**The host** takes a new slot for each plan, and moves the counters past every slot that it has sent. It never lends the witness for authorization. Every wallet, with tokens or without, marks one fee note and takes it first as an input.

**Theorem 4.2 (tokens, a sketch).** Model $H$ as a random oracle, make the assumptions of Section 3, and let the recursive wallet's ledger facts L1–L5 hold for the changed authorization statement, with a token approval counted in L4. Let the adversary control all hosts and files, with the keys that they hold, and use any clones, builds and approvals of the device. Then every mined bundle of an honest single-owner account either has an approved txid, or corresponds to a token approval that no other mined bundle uses. In the second case it pays that approval's payee, under $K$, a value in its range, within its fee cap and by epoch $Z+1$. It spends one of the account's fee notes, and the remainder goes to its own fee note, which is recoverable. With $Q$ queries and $J$ tokens, this fails with probability at most $\varepsilon_X+(Q+J)^22^{-256}$, plus the probability of a forgery.

If the host's files are intact, and they, its words $\zeta$ and its requests are unseen, then the route stays hidden up to $L(\varepsilon_W+2\,\mathsf{prf})$ for $L$ released proofs, apart from timing and the traffic between host and device.

*Proof sketch.* We show by induction along the chain that a device built every leaf of $\Gamma$, and that the bundles holding a booklet $x$ form a single path of fee notes, along which $`\mathsf{cnt}_\pi`$ passes each slot that is used.

In a signed approval the device built $\gamma$, and no other kind of approval makes one in that domain. On the token route the host builds it, but the statement copies $\Gamma$ from the spent fee note and lets no counter fall. A note whose $\psi$ opens under $\mathsf{avk}$ is the fee note of an earlier bundle of that account, and it is spent once, by L1 and L2. A booklet cannot be installed twice to reset its counter, because $x$ fixes $\rho$, and so one input, and it fixes the position.

Extraction on the token route yields $y$. Until it is approved, $y$ is uniform and enters only one hash, and honest proofs hold only approved tokens. The action statement opens the descriptor in the same way as the authorization, so the bundle is well-formed in the recursive wallet's sense. The proof of its Theorem 9.3(a) uses nothing more to show that the fee note is in Rec.

For hiding, replace each proof by one on the signed route for the same statement. Make each plan's random values uniform, as outputs under its own $\zeta$. As in Theorem 3.5, this is one hop for each plan, and it does not need $\mathsf{hk}$ to be secret. That route reads $\gamma$ and not $\eta$, so $\gamma$ is then a PRF output that hides the state, at one more hop. The keys $\zeta$ and $\eta$ of different plans are drawn independently, so these hops need no term for repeats. ∎

A reply is a token and a path of twelve hashes, 416 bytes against 29 kB. The device must rebuild the booklet's tree to get the path. That is three hash calls for each of the 4,096 leaves and one for each of the 4,095 nodes above them, or 16.8 million cycles at [1,025 per call](../../code/shared/device-kit/calls.out). On the basis that gives the hash signer 6–9 s, with two passes, [we compute](../../code/wallets/wallet-options/either-order/stock_prices.out) 0.6–0.9 s. A token thus removes most of the wait for the device, but only for a repeat payment, without text, that the one fee note can cover. A hash signer [tuned for speed at the price of length](../signing/hash-signer-many-keys.md) shortens that wait for every payment.

Suppose that the ranges are adjacent and of full width, and treat amounts as real numbers. Then no table of fewer than 4,096 tokens can make eight payments of each amount in their span, as long as each payment shows one token of its own, the approved sum exceeds the amount by at most that relative width, and a host can move no more than was approved. This is the case $k=1$ of Proposition 2(i) in our [lower bound on tables of tokens](../signing/payment-token-floors.md), which counts tokens and not hash calls.

A token also approves less precisely than a signature, since it covers a screen and not a txid. The host chooses the last 0.8% of the value, the input and so the change, the payment's number on the channel, its randomness, and its dates up to $Z$. A token that the host holds back stays valid after its plan is abandoned. Whether the recursive wallet's other results survive these freedoms is open.

## 5. Options on other pages

A stateful wallet can also keep its *history proofs*, which show that a note was unspent in past epochs, and extend them in a chain (Appendix G of [the specification](../systems/recursive-design-specification.md)). It can [bind an approval to a prefix of the chain](paying-once.md), which helps it avoid paying twice. And the outer signature of Section 3 might be a proof that the device makes, [of a hash preimage](../signing/signer-proof-payments.md) or [of an AES key](../signing/aes-proof-signature-quorums.md), or be under [a shifted lattice key](../keys/shift-after-sign-signature.md) that the host keeps to its limit of two signatures. Whether these signers fit this wallet is open.

## 6. Checking the chain tip

The recursive wallet reads no block headers. It believes its clock, a checkpoint in its software, and whatever a server says is the tip of the chain. Before doing anything lasting, it asks that two servers agree (Section 4 of [that wallet](stateful-light-wallet.md)). Can it check one server's claim for itself?

A light client usually compares the chains that several servers offer. That is the setting of FlyClient, by [Bünz, Kiffer, Luu and Zamani](https://eprint.iacr.org/2019/226), which samples a logarithmic number of headers and needs one of its servers to be honest. It improves on the non-interactive proofs of proof of work of [Kiayias, Miller and Zindros](https://eprint.iacr.org/2017/963). [Abusalah, Fuchsbauer, Gaži and Klein](https://eprint.iacr.org/2022/240) get guarantees from a single dishonest server by using proofs of sequential work, and [Westerkamp and Eberhardt](https://eprint.iacr.org/2020/433) check batches of headers inside a SNARK.

We compare the chain with the clock, and ask that its work keep up with about half the usual pace. Take a liar with a tenth of the honest miners' hash rate. If its fork began a day ago, the honest chain has grown by 1,152 blocks. The wallet asks for 568 blocks' worth of work, and the liar has about 115. A recent fork needs less to keep up, so the wallet also credits a payment only under 24 blocks' worth. The clock gives the liar 64 block times to mine those, in which it can expect to find 6 or 7. Over a year of trying it may still get lucky, so the wallet treats a block as final only under 100 blocks' worth.

With every header checked, we estimate that finality at 100 is safe against such a liar, while credits at 24 get a much weaker guarantee. A sampled version reads a quarter as much each day, and guarantees less. Neither catches a server that omits a payment, and any server can leave the wallet unchecked by refusing to cooperate.

### The check

We measure time in block intervals of 75 s. A *header record* holds a header's hash, the digest of its block's body, its declared work $d$ and its time. The records form a Merkle tree, in which each node also carries the total work, the largest $d$ and the earliest time beneath it. We call that the node's time, and say that later records lie *above* earlier ones.

The wallet keeps a *point* on the chain that it trusts. This consists of a height $a$, the hash and the tree's frontier at that height, the mean work $u$ of the epoch before, and the time of the node $N_0$ over its last 32 or more records.

1. **Ask.** Send $a$, and get a list of nodes that covers the later records. These records may number at most twice the point's age, plus 16. Only then read the clock and draw challenges.

2. **Verify.** In the *full* check, each node is a single record. The server sends all the headers, which must form a chain with valid work. The *sampled* check needs a new field in each header, with the root and number of the records below it. The list is then a fixed cover, with 32 single records at the top and 8 nodes for each doubling of depth. From each node the wallet draws one record, with probability proportional to $d$. That record must *pass*, meaning that its header, its work, the totals along its path and the new field all agree.

3. **Weigh.** A node $M$ has weight $w_M=(\text{total work})/\max(u,\text{largest }d)$. So an ordinary block weighs about 1, a cheap header weighs little, and one lucky header cannot count for many. In the full check, $L(N)$ is the total weight above the node $N$. In the sampled check, suppose that only a share $s_M$ of each node's work is real. All the samples then pass with probability $\prod s_M$. So we take $L(N)$ to be the least $\sum s_Mw_M$ over the nodes above $N$, subject to $\prod s_M\ge 2^{-32}$, with $s_M=1$ for single records.

4. **Compare with the clock.** For $N_0$ and every node $N$ in the list, let $z$ be the clock minus the node's time, and subtract a slack of 16 from $z$ if $`L(N)<24`$. Require $L(N)\ge f(z)$, where $f(z)=z/2-8$ in the full check and $`f(z)=\min(z/2-8,\ z/5+4)`$ in the sampled one. Let $b_K$ be the block that ends the last node with $L(N)\ge K$. The wallet credits payments up to $`b_{24}`$, and treats the chain as final up to $`b_{100}`$.

5. **Move on.** If the list is accepted, move the point to the last start of an epoch that is under $`b_{100}`$ and at least 256 blocks deep. If not, mark the view as unchecked, and treat nothing in it as final. After two epochs of this, the wait is longer than Section 2 of the recursive wallet allows.

A software update replaces the point if its checkpoint is newer, or disagrees.

The sampled check asks for less because step 3 can discount even an honest chain to about 0.4 of its weight. Half of that is a fifth, and this lower bar is what sampling costs in security.

### What a liar can do

We model proof of work as ideal. A query at work $d$ wins a header with probability $1/d$, and each record that the adversary lists counts as a query. The other hashes are random oracles, with $q$ queries in all. Honest miners are those connected to the honest network. They extend valid chains, and their headers' hashes cannot be predicted. Their timestamps and the wallet's clock are each within 1 of the true time. The wallet's point is true and has an honest record in $N_0$, and every point has $`u\ge d^{*}`$ for some fixed $`d^{*}`$.

The adversary, together with any miners that it has cut off from the network, whose records count as its own, makes $`\beta d^{*}`$ queries per unit of time. Think of $\beta$ as its hash rate divided by the honest rate, times any growth in mining since blocks took work $`d^{*}`$. It runs for time $Y$ and sends $Q$ lists. Let $T=q^22^{-256}$, plus $Q2^{-32}$ for the sampled check, and let

```math
\varepsilon_z(K)=\sum_{n\ge K}e^{-m}(em/n)^n,\qquad m=\beta\,(f^{-1}(n+1)+3+z),
```

where a term is 1 if $m\ge n$. Each term is a Chernoff bound on mining weight $n$ in the time that the clock allows for it, with slack $z$.

**Theorem 6.1 (checked tips).** In this model, let $K\ge 24$ be an integer.

(i) The wallet accepts a $b_K$ that is neither an honest block nor under one with probability at most $(Y+1)\varepsilon_0(K)+T$.

(ii) For any fixed integer $j\ge 1$, let $\mathrm{CP}(j)$ be the probability that, within the time $Y$, an honest miner drops records of weight $j$ or more from its chain, weighed as in step 3. The wallet accepts a $b_K$ that is neither an honest block nor under one, or that is dropped within that time, with probability at most $`(Y+1)\varepsilon_{16}(K-j)+T+\mathrm{CP}(j)`$.

(iii) For $z\ge 0$, the wallet accepts a list with no honest header from the last $z+18$ units of time with probability at most $`(Y+1)\varepsilon_{16}(\lfloor f(z)\rfloor)+T`$.

(iv) As the point moves, it can become false only through the event of (ii) with $K=100$, or after moving to where $N_0$ has no honest record.

*Proof.* Let $g$ be the last honest record that passes, which at worst lies in $N_0$. Let $N_g$ be its node, and call the clock minus that node's time its *age*. The parent hash or the new field in $g$ fixes everything below it. So the time of $N_g$ is no later than that of $g$, and if $b_K$ is at or below $g$, it is a true block.

(i) Otherwise $L(N_g)\ge K$, so there is no slack, and $L(N_g)\ge n=\lfloor\max(K,f(\text{age}))\rfloor$. The log of oracle queries fixes which records pass before the challenges are drawn, and sampling accepts with the product of the passing shares. So except with probability $2^{-32}$, the passing records above $g$ weigh at least $n$, and each weighs at most $`\min(1,d/d^{*})`$. They are distinct and are the adversary's. It queried them after the hash of $g$ was known, so within time $f^{-1}(n+1)+2$.

Whatever $d$ the adversary chooses, convexity shows that the weight $X$ added by one query has $`\mathbb{E}\,e^{\rho X}\le\exp((e^{\rho}-1)/d^{*})`$. Apply the Chernoff bound, and sum over $n$ and over the whole-numbered instants at which the interval may start. Rounding to those instants adds 1 to its length.

(ii) Split the weight above $b_K$ at $g$. If at least $j$ of it lies at or below $g$, then $b_K$ is a true block, and dropping it means that the miner of $g$ drops that weight. Otherwise weight $K-j$ is the adversary's, and we argue as in (i), with slack 16.

(iii) The age less the slack is then at least $z$, so $L(N_g)\ge f(z)$, and we argue as in (i) again.

(iv) Each new point lies under $`b_{100}`$, and (ii) applies as long as the old point is true and has an honest record in $N_0$. ∎

[A toy client](../../code/wallets/wallet-options/checked-tips/client.py) tries a list of lies against these rules. A wallet with a false point can be held on a false chain until its software is updated.

### Figures

Credits, finality and the point all need part (ii) of the theorem, because a block that was honestly mined can still be dropped. The table gives the reads, for headers of 1.5 kB, records of 76 bytes and nodes of 56, and [estimates of that bound](../../code/wallets/wallet-options/checked-tips/bounds.py) without the term $T$. They take $\mathrm{CP}(j)$ from a simple race between the adversary and the honest miners, as $r^j/(1-r)$ per unit of time with $r=4\beta/(1+\beta)^2$, and use the best $j$.

| | Full | Sampled |
| --- | --- | --- |
| Read per day, at three syncs | 1.73 MB | 0.43 MB |
| Read to restore, from a checkpoint three months old | 158 MB | 0.24 MB, plus 32 MB per year of records |
| A credit dropped, $\beta=0.05$, within a day | 0.01 | 0.1 |
| The same, within a year | vacuous | vacuous |
| A final block dropped, $\beta=0.1$, within a year | $10^{-11}$ | 0.3 |
| The same, $\beta=0.2$ | vacuous | vacuous |

So with our parameters, the full check secures finality to about a tenth of the honest rate. The sampled check does not, and neither check guarantees a year of credits.

The same race prices the second case of (iv). There a true chain has $n\ge 32$ of the adversary's blocks in a row. In this race blocks have equal work and reach every honest miner at once. Each honest block then raises the height of the honest miners' chain, so they mined at most $n$ blocks while the adversary mined these. That has probability at most $r^n$, and the sum is $r^{32}/(1-r)$ per unit of time. Over a year [we estimate](../../code/wallets/wallet-options/checked-tips/bounds.out) $3\cdot 10^{-10}$ at $\beta=0.1$.

Those are upper bounds. In the other direction, an attacker with about a third of the honest rate can defeat our sampler. It spreads its real work evenly over the nodes, and pads its fork with cheap headers to twice the honest length. In [a toy model](../../code/wallets/wallet-options/checked-tips/shaped_forks.py), it gets a false block accepted as final in 12 of 20 runs at $\beta=0.36$, and in 4 of 20 at $\beta=0.33$. The attack only has to clear our lower bar, with no honest chain to outweigh, so it does not bear on FlyClient.

The checks can also refuse an honest chain. In [the script's simulation](../../code/wallets/wallet-options/checked-tips/bounds.out), of 400 runs for each of two speeds of adjusting the difficulty, that is rare so long as miners back-date headers by at most 24 units and the hash rate holds up. When the rate falls to 0.6 of that at the point, the full check refuses 1 or 11 of the 400, and at 0.5 it refuses most. The sampled check refuses 1 or 11 at 0.8, 26 or 59 at 0.7, and over half at 0.6. Back-dating one header in ten by 32 units makes either check refuse 13–27% of the runs.
