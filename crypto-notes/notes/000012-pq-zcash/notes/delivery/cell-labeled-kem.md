# Anonymous delivery with wrapped ML-KEM in the cell design

A shielded payment carries a ciphertext that tells the payee how to open the new note, and wallets find their money by trying to decrypt every one. The ciphertext must not show whom it is for, even to an attacker who posts ciphertexts of its own and learns whether some wallet accepts them. Can ML-KEM do this job?

It can, inside a wrapper that adds 48 bytes. The payer derives ML-KEM's random message by hashing a seed with part of the address and a *label*, which identifies the output. The payee recovers the seed, repeats the encryption and accepts only an exact match, in the manner of [Fujisaki and Okamoto](https://doi.org/10.1007/3-540-48405-1_34). A ciphertext copied under another label then fails, and an attacker who makes a valid one must already have hashed its contents. So a proof can answer decryptions from the list of hash queries, with no secret key, and anonymity reduces to a game without decryption (Theorem A).

[Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) study anonymity for post-quantum KEMs, together with *robustness*, by which trial decryption does not accept what was meant for someone else. They show that a KEM which rejects implicitly, as ML-KEM does, need not pass either property on to the usual hybrid encryption. Our wrapper rejects explicitly. As they recount, Bellare, Boldyreva, Desai and Pointcheval first defined anonymity, and [Abdalla, Bellare and Neven](https://eprint.iacr.org/2008/440) robustness. Hayashi and Tanaka showed that the original transform of Fujisaki and Okamoto strengthens anonymity in the random-oracle model.

The price is in the addresses. Each contains an ML-KEM key, and a wallet must try every one of its keys on every ciphertext. We give a wallet eight keys, so two of its addresses, drawn at random, visibly share one with probability 1/8.

Our setting is [the cell design](../systems/cell-design.md), which builds each transaction from identical *cells*. A cell has two *actions*, each of which spends a note and makes one. For any suitable KEM, we also show that approved payments are found and can be opened for spending (Theorem F), and that outputs reveal only a stated leakage (Theorem P). Numbered rules and events are those of [the design's specification](../systems/cell-specification.md).

The proofs cover classical attackers, and treat the hash $G$, and where stated the pseudorandom function $F$, as random oracles. [A companion page](delivery-kem-quantum.md) covers quantum queries. Hashes in the circuit are in the design's *keyed-data mode* (its Appendix A.12), where a commitment is a direct hash of its fields. Its Appendix C.2 says what carries over to the specification's standard mode.

## 1. What the wallet needs of a KEM

The specification calls its KEM DK, for *diversified labeled KEM*. To issue an address, a wallet picks a 16-byte *diversifier* $d$, and derives from its secret *detection key* $dt$ an encapsulation key $ek$ and a 32-byte tag $sg$. Only a holder of $dt$ can compute the tag, so it marks $d$ as issued. The address also has an *address key* $pk$, which enters the note commitment $cm$ and which the KEM never reads.

A payer encrypts a seed $\mu$ under a label $ad$ deterministically, as $c = \mathrm{Enc}(d, sg, ek, \mu, ad)$. The payee's Dec returns $(d, \mu)$ only if they encrypt to $c$ again, and otherwise rejects. One such attempt is a *trial*. Both sides derive the *note key* $k = G_K(\mu, ad, d, pk)$. The wallet's whole test, called In, runs Dec and then opens the note under $k$. A cell that pays nobody carries a filler in place of $c$.

Whoever knows the seed can also recover $d$ from $(c, ad)$, exactly and without $ek$. Our bounds are written for 256-bit seeds.

We ask for three properties. *Correctness* (DK1) is that an attacker who picks an honest address, a label and a canonically encoded seed makes Dec give the wrong answer on their encryption, or reject it, with probability at most $e_f$. *Binding* (DK3) is that all addresses and seeds that reproduce one $(c, ad, cm)$ agree on $(d, sg, ek)$. *Anonymity* (DK2′) is a game with four oracles, whose arguments the attacker picks adaptively.

- New$`(W)`$ creates a wallet with a uniform $dt$, which no oracle reveals.
- Issue$`(W, d)`$ returns the $(sg, ek)$ of an address $i$.
- Chal$`(i, ad, pk)`$ pays that address with a uniform seed. Its $`j`$th call returns $(c_j, k_j)$.
- Dec$`(W, ad, c)`$ runs a trial. On a challenge pair $(ad_j, c_j)$ it returns $j$ in place of the seed.

That is the real world. In the ideal world, an address is made only from $d$ and its *class*, which says which earlier addresses share its $ek$. Chal returns a filler and a uniform key. Dec accepts a challenge pair exactly when $W$ owns the address that was paid. On any other input it runs, for each address of $W$, a test that does not depend on the owner. We write $`e_{DK}`$ for the advantage in telling the two worlds apart. It also bounds the game DK2, in which the attacker has In rather than Dec, and In opens a challenge pair under $k_j$ and the address's $pk$.

If answers are *merged*, so that the attacker does not see which wallet gave them, the ideal world shows only classes. An attacker who sees which wallet reacts learns the owner, though never a key. A payment passes for filler as long as answers at its label are withheld.

The bounds use these counts.

| Symbol | Number of |
|-|-|
| $q$; $q_1$ | oracle queries; those before the last Issue, Chal or trial. Honest queries outside trials count, and so does each Issue |
| $n_W$ | wallets, one for each detection key and choice of KEM |
| $D$; $D_1$; $\nu$ | addresses; the most in one wallet; the most with one $d$ |
| $n_C$; $m$ | payments; the most under one label |
| $q_D$ | trials |

We write CR for the probability of a hash collision, and prf for the advantage against the derivation of keys from $dt$.

## 2. Wrapped ML-KEM

In the scheme, which we call MK, a wallet has $g = 8$ ML-KEM key pairs, and a secret pseudorandom function $\mathrm{scope}(d)$ picks one for each address. A wallet's addresses thus fall into $g$ classes. With a 32-byte seed, Enc computes

```math
m_c = G_c(\mu, ad, d, sg), \qquad (K, ct) = \mathrm{Encaps}(ek, m_c),
```

```math
w = \mu \oplus G_w(K, ad), \qquad x = d \oplus M(\mu, ad),
```

and outputs $c = (ct, w, x)$. Encaps is FIPS 203's internal, deterministic encapsulation, for ML-KEM-1024 unless we say otherwise. The functions $G_c$, $G_w$, $M$ and $G_K$ are $G$ under different tags.

Dec runs this backward under each of the $g$ keys: $ct$ gives $K$, which gives $\mu$, which gives $d$, and so $sg$ and $m_c$. It accepts if $\mathrm{scope}(d)$ is the key in use and encapsulating $m_c$ gives $(K, ct)$ again. A filler is an encapsulation to a throwaway key, with uniform $w$ and $x$.

Each piece stops an attack on our wrapper. Suppose that an attacker holds two addresses with different keys. It pays the first, but encapsulates to the key of the second. Without the test of the scope, the payment would be credited just when one wallet owns both. Without the test of $m_c$, Dec could accept a payment whose $x$ an observer had altered. Without $sg$, it would answer for diversifiers that were never issued (Appendix D.1 of [the sealed-cell design](../systems/sealed-cell-design.md)). And uniform bytes would not do as filler, because ML-KEM's compressed coefficients are biased, as [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086) explain in their Section 2.4, where they remove the bias by an encoding, Kemeleon, that rejects some ciphertexts. [The prototype's tests](../../code/shared/cell-prototype/delivery/tests/attacks.rs) run all four attacks, the second with $g = 1$.

### Anonymity

We use three facts about ML-KEM. The first is its failure rate $\delta$, as an average over keys and messages.

The second is that $K$ and $ct$ are well spread. The key $K$ is the first half of $G'(m_c \Vert H(ek))$, where $G'$ and $H$ are the standard's hashes. Let $\sigma$ be the largest probability that a uniform $m_c$ gives a fixed $K$. For a random $G'$ we may take $\sigma \le 2^{-249}$, since a value has 128 preimages with probability at most $2^{-716}$, and even $2^{67}$ keys have only $2^{323}$ values in all. For $ct$, we use that no three messages give one $ct$ under a key. If $G'$ and ML-KEM's expansions are random, both properties hold for all the keys in play, outside a share $2^{-459}$ of the oracles per key (Step 1 in the proof of Lemma 3 in the sealed-cell design's Appendix D.2). Theorems A, K, B and C(b) take both as given, and their term for pairs, which counts each pair twice, covers that share.

The third is *strong pseudorandomness*. Let spr be the advantage, without any decapsulation oracle, in telling $(ek, ct, K)$ from $(ek, ct', K')$, where $ct'$ is an encapsulation to a fresh key and $K'$ is uniform.

**Lemma M (strong pseudorandomness).** Let $G'$ and the expansion of the public matrix be random oracles. Then

```math
\mathrm{spr} \le 4\,\mathrm{pr} + 2q\,2^{-256}, \qquad \mathrm{pr} \le 3\,(\mathrm{MLWE} + \mathrm{PRF}).
```

Here pr is the advantage in telling the underlying encryption of a known message from a compressed uniform vector, given $ek$. MLWE is the advantage against Module-LWE with 5 rows, rank 4 and $\eta = 2$, and PRF is that against the standard's expansions of secret seeds, including $G'$ in key generation. Also, spr is at most the sum of the passive advantages against indistinguishability and anonymity.

*Proof.* Draw $K$ and the encryption randomness privately, which changes nothing until $m_c$ is queried. Replace $ct$ by a compressed uniform vector, paying pr for the output and pr for that query, which is now a blind guess. Do the same for $ct'$. To bound pr, follow the proof for Kyber by [Bos et al.](https://eprint.iacr.org/2017/634): make the public vector uniform, then the ciphertext, and then restore the public vector. Each step costs one MLWE and one PRF term. For the last claim, replace $K$ and then $ct$. ∎

Let there be $n_K = g n_W$ keys, with at most $n_1$ payments to each.

**Theorem A (anonymity).** With ideal, independent keys, MK's correctness error is at most

```math
e_f = (q_1 + n_C)\,n_K \delta + (q_1 + g n_C)^2 \sigma,
```

and deriving the keys from $dt$ adds prf. The advantage against its anonymity is

```math
e_{DK} \le \mathrm{prf} + e_f + (q_1 + n_C)\,n_W 2^{-256} + g q_D \sigma + 2 n_K n_1\,\mathrm{spr} + 4(q + n_C)\,m\,2^{-256}.
```

The ideal world's test reads the list of queries to $G_c$. If it holds a secret key for each class instead, add $e_f + g q_D \sigma$.

*Proof.* *Step 1: ideal keys.* At cost prf, make the keys independent and the tags and scopes uniform. The keys are drawn first, so the largest of their failure rates is at most $n_K \delta$ on average. We will use one fact repeatedly.

(∗) A secret key and $ct$ fix $K$, so a fresh value of $G_c$ passes Dec's test with probability at most $\sigma$. The same bound covers a fresh value that encrypts to $ct$ but fails to decrypt, by case (ii) in the proof of Lemma 3 in the sealed-cell design's Appendix D.2.

Now let Dec reject every unissued $d$. The attacker has queried $G_c$ at such a point only if it guessed the tag. Otherwise nobody has queried the point, and the second event of Step 2 pays for it. We also count it as a guess when an Issue returns the $(d, sg)$ of another wallet. Like a query, each Issue does so with probability at most $n_W 2^{-256}$.

*Step 2: no secret keys.* Let Dec search the queries to $G_c$, made by the attacker or by Chal at addresses of $W$, for one that encrypts to $c$. If there is one, and its $m_c$ decrypts correctly, the real Dec accepts it too. So the two differ only if one of $q_1 + n_C$ fresh messages fails to decrypt, or the real Dec accepts at a point that nobody queried, or two queried points give one $c$. By (∗), the second event costs $\sigma$ per trial and key, and the third $\sigma$ per pair. No secret key is used now, and different classes have independent keys.

*Step 3: ideal challenges.* Draw $m$ distinct seeds for each label in advance, and make three changes. First, Chal draws $m_c$, the mask on $d$ and $k$ privately, which goes unnoticed until the attacker queries $G_c$, $M$ or $G_K$ at a drawn $(\mu, ad)$. Second, each $(ct_j, K_j)$ becomes a filler's ciphertext and a uniform key, by $n_K n_1$ hybrids for spr. Third, $w_j$ becomes uniform, which goes unnoticed until $G_w(K_j, ad_j)$ is queried. This is the ideal world. It never uses the seeds, so a query at one is a blind guess, and carrying that event through the last two changes doubles their cost. ∎

The terms spr, pr, MLWE and PRF are taken at the size of the reduction. It runs the attacker, makes up to $n_K + n_C$ keys, and samples the oracles lazily. For each of the $q_1 + n_C$ queries to $G_c$ it encapsulates once, under the key of the address named, and stores the result, so that a trial is a lookup. Its time and memory thus grow linearly in the counts. Each query to $G_c$ brings one query to each of $G'$, $G_w$ and $M$, which still meet at most $q$ inputs apiece. The reduction for prf, and that of Theorem B below, instead run up to $g q_D$ decapsulations and encapsulations for the trials.

Hybrid by hybrid, the query term of Lemma M would cost $4 n_K n_1 2^{-256}$ per query. A query to $G'$ names one key, though, and treating all payments at once saves most of that factor.

**Lemma M′ (all payments at once).** Let all the hashes inside ML-KEM be random oracles. In Theorem A, the term $`2 n_K n_1\,\mathrm{spr}`$ may be replaced by $`24\,n_K n_1\,\mathrm{MLWE} + 13\,q\,(n_K + n_C)\,2^{-256}`$.

*Proof.* We bound the second change of Step 3 directly, and double the result. Draw all keys at the start, the fillers' among them. Their hashes $H(ek)$ are distinct, except with probability $(n_K + n_C)^2 2^{-257}$, and $q \ge n_K + n_C$ because honest queries count.

Make the expansions of secret seeds private. Each key has two seeds, and once their expansions are private neither is used again. So this costs $`2q\,2^{-256}`$ per key, which we pay twice for the wallets' keys, once on each side of the change. Next, draw every $K_j$ and its encryption randomness $r_j$ privately, which changes nothing until $G'$ is queried at a payment's message and key. The expansion of $r_j$ can then be made private too, for $q n_C 2^{-256}$. Replace the ciphertexts one by one by compressed uniform vectors, in $n_K n_1$ hybrids. Each costs 3 MLWE for the output and as much for the event of such a query, which the reduction sees because it knows all the messages. After that the messages are unused, and a query matches at most $n_1 \le n_C$ of them. Do the same from the fillers' side, where there are $n_C \le n_K n_1$ hybrids and a query matches at most one message. The query terms add up to at most $`6.5\,q(n_K + n_C)2^{-256}`$. ∎

### Two variants

A trial costs $g$ decapsulations and $g$ encapsulations. The *cheaper test* saves the encapsulations. It keeps the test of the scope, and in place of encapsulating again it checks that $m_c$ gives the key $K$ that decapsulation returned, by one call to $G'$. It accepts whatever Dec accepts, and more only if two messages give one $K$, or if a message's $K$ equals the key $J(z, ct)$ that ML-KEM returns on a rejection.

**Theorem K (the cheaper test).** Let $G'$, $J$ and ML-KEM's expansions of the matrix and of the encryption randomness be random oracles too, and take $\sigma = 2^{-249}$. If wallets use the cheaper test, the bound on $`e_{DK}`$ in Theorem A holds with $(q_1 + n_C)^2 \sigma + g q_D 2^{-254}$ added, or twice that if the ideal world holds secret keys and runs the cheaper test too.

*Proof.* Take the game after Step 2, in which Dec searches the queries to $G_c$. The first sentence of (∗) uses only the test on $K$, so Steps 1 and 2 already pay for a cheaper test that passes at a point that nobody queried. It remains to bound, in this game, the event that at some trial and key the cheaper test passes at a queried point $b$, whose $m_c$ does not encapsulate to $ct$. Outside the guessing event of Step 1, $b$ was queried after its address was issued and has one key, with hash $h$. Let the game read $K_b$, the first half of $G'(m_c \Vert h)$, and $G_w(K_b, ad)$ as soon as $b$ is queried. Trials no longer decapsulate, so they read nothing more, and the event that we bound has no effect on the run. Put $Q = q_1 + n_C$ and $p = 2^{-256}$.

We set aside two events. The first is that two values of $K$ or $J$ that have been read agree, at distinct inputs. At most $Q$ are read, so this costs $Q^2 p/2$. The second is that two queried points with one label have the same $\mu \oplus G_w(K_b, ad)$. When the $j$th query is a point $b$, its $K_b$ equals an earlier one, or a key at which $G_w$ was queried, with probability at most $j \sigma$. Otherwise $G_w(K_b, ad)$ is fresh, and meets an earlier point's value with probability at most $jp$. This costs $Q^2(\sigma + p)/2$.

Now fix a trial and a key, and let $m'$ be the decryption of $ct$. Suppose first that decapsulation returns the key of $m'$, so that $m'$ encrypts to $ct$ and differs from $m_c$. If $G'(m' \Vert h)$ has been read, this is the first event. If not, its encryption randomness is fresh, and gives $ct$ with probability at most $2^{-255}$, outside an event of probability $2^{-348}$ (Section 2 of [trial decapsulation](trial-decapsulation.md)). Suppose instead that it returns $J(z, ct)$. If that value has been read, this is again the first event. If not, it is uniform and independent of the run. It must equal $K_b$ for a point $b$ whose $\mu \oplus G_w(K_b, ad)$ is $w$. Outside the second event there is at most one such point, so this has probability $p$. The slack in the sum covers the $2^{-348}$. ∎

Theorem QK of the companion page compares the two tests for quantum attackers, who may hold all the keys.

We can also do without the list of queries, by assuming more of ML-KEM.

**Assumption (spr under Decaps).** In the game for spr, let the attacker decapsulate under the secret key of $ek$: any ciphertext before the challenge, and any other ciphertext after it. Its advantage is small, at the running time of our attacker and the reduction together.

[Xagawa](https://eprint.iacr.org/2021/1323) studies this notion as SPR-CCA, and [Maram and Xagawa](https://eprint.iacr.org/2022/1696) treat it for round-3 Kyber, whose key also hashes the ciphertext. Their games show the challenge together with $ek$. With ML-KEM's hashes as random oracles, the phase before the challenge adds about $2^{-254}$ for each decapsulation in it. A reduction holds the challenge back, and fails only if it is asked for that ciphertext early. At most two messages give one $ct$ under a key, so in each world a decapsulation hits it with probability at most $2^{-255}$.

Lemma X in Appendix D of [the standard-parts design](../systems/standard-parts-design.md) treats ML-KEM, with a compressed uniform vector in place of $ct'$. Passing from that vector to $ct'$ adds $`2\,\mathrm{pr} + q\,2^{-256}`$, as in the proof of Lemma M. Xagawa's Theorem 4.1 allows quantum queries, and for ML-KEM it charges $`4 \cdot 2^{-128}`$ for each decapsulation and each query to $J$. At the counts used below, the factor $`2 n_K n_1 = 2^{132}`$ takes one such charge above 1, so there Theorem B rests on the assumption alone.

**Theorem B (anonymity from spr under Decaps).** Let the ideal world hold a real key for each class. The bound of Theorem A holds with spr under Decaps, with $n_C n_K \delta$ as the term in $\delta$, with $q + g q_D$ for $q$, and with $e_f$ and $g q_D \sigma$ counted twice.

*Proof.* Skip the search of Step 2. Let Dec answer a challenge pair by ownership, which differs only if the challenge fails to decrypt. This is the term $n_C n_K \delta$. Let it also reject a challenge's $ct_j$ beside another $(ad, w, x)$ or under another key. The input to $G_c$ then differs from the challenge's. If nobody has queried it, (∗) applies. If someone has, the later of the two queries gave a fresh message that encrypts to a ciphertext already fixed. By (∗) this costs at most $2\sigma$ per pair of a query and a challenge, within the term for pairs. Send every other $ct$ to the decapsulation oracle, run Step 3, and then undo the rejection. ∎

Theorem QM of the companion page proves a quantum bound from Module-LWE.

### Attackers who hold keys

**Theorem C (binding and correctness).** (a) MK meets DK3 against any parties, by collision resistance alone. This includes that of $H$, of $G$, of the first half of $G'$, and of $F$ in its key. (b) If $F$ is a random oracle, the bound $e_f$ holds against an attacker who knows $dt$. Against a member of a shared account who picks $dt$, its term in $\delta$ becomes $g q^2 \delta/2$.

*Proof.* (a) The commitment fixes $(\mu, ad, d)$, as in Theorem F(b) below. Then $w$ fixes $K$, which fixes $m_c$ and $ek$, and $m_c$ fixes $sg$. (b) The choice of $d$ changes none of the wallet's keys, and messages are still outputs of $G_c$. An attacker who picks $dt$ sees at most $g q^2/2$ pairs of a random key and a random message, and we take a union bound over them. ∎

### The bounds in numbers

The design wants no counters or limits on use (DK5), so we [evaluate the bounds](../../code/delivery/cell-labeled-kem/) at $n_W = n_C = n_1 = 2^{64}$ and $m = 2^{10}$. A query guesses a seed with probability $2^{-244}$, and a tag with $2^{-192}$. The term for pairs reaches 1/2 at $q_1 = 2^{124}$, or at $2^{123.5}$ with the cheaper test. By Lemma M′, ML-KEM's own hashes cost $2^{-185}$ per query, and the MLWE term is multiplied by $`24\,n_K n_1 \approx 2^{135.6}`$.

Lemmas M and M′ and Theorems A, K, B and C also hold for ML-KEM-768 and ML-KEM-512. Lemma M then has rank 3 or 2, one more row than the rank, and the set's noise widths (Section G of [the scanning wallet](../wallets/scan-stateless-wallet.md)). The proof cited in (∗) covers their 10-bit compression. Here are the failure terms, at the rates of FIPS 203, which are heuristic estimates ([Barbosa et al.](https://eprint.iacr.org/2025/1562)).

| | ML-KEM-1024 | ML-KEM-768 | ML-KEM-512 |
|-|-:|-:|-:|
| Bytes of $c$ | 1,616 | 1,136 | 816 |
| $\delta$ | $2^{-174.8}$ | $2^{-164.8}$ | $2^{-138.8}$ |
| The payments' part, $n_C n_K \delta$ | $2^{-43.8}$ | $2^{-33.8}$ | $2^{-7.8}$ |
| Queries to reach 1/2, for $2^{64}$ wallets | $2^{106.8}$ | $2^{96.8}$ | $2^{70.8}$ |
| Queries to reach 1/2, for one wallet | $2^{170.8}$ | $2^{160.8}$ | $2^{134.8}$ |
| Queries to reach 1/2, if the attacker picks $dt$ | $2^{85.9}$ | $2^{80.9}$ | $2^{67.9}$ |

With $2^{64}$ wallets, the failure term gives out before the hash terms. That is a limit of the proof, which charges every query and payment for all $n_K$ keys. So is the last row, where the proof charges for every pair of a key and a message, whether or not the attacker tests it.

The table leaves out the lattice term. [The core-SVP estimate](../../code/shared/lattice_size.py), which counts the primal attack alone, gives block sizes $b$ of 877 and 625 for the two larger sets, with as many rows as the rank or one more, and 405 for the key of ML-KEM-512. As a rough rule, let MLWE be $T/2^{0.292b}$, where $T$ is the reduction's whole work, honest payments and trials included. With $2^{64}$ wallets the term then reaches 1/2 at $T = 2^{119.5}$ for ML-KEM-1024, or near $2^{105}$ if [dual and hybrid attacks](../../code/shared/lattice_prices.out) are counted. For the two smaller sets it exceeds 1 at the $2^{64}$ honest payments alone, so on this rule the bound says nothing there. For one wallet the factor is $2^{71.6}$, and the term reaches 1/2 at $2^{183.5}$ and $2^{109.9}$ for the two larger sets. It still exceeds 1 for ML-KEM-512. This too is a limit of the proof, which pays one hybrid for each key and each payment that it might get.

## 3. The note's contents and the detection key

From here on, any KEM with the properties of Section 1 will do, except that Theorem P also says how it carries $d$.

A note has a 51-bit value $v$, an address key $pk$ and a field $\rho$, which is the *nullifier* $nf$ that its action publishes to mark the old note as spent. The address key is a hash $`H_{pk}`$ of the owner's identifier $ow$ and a blinding value $bl$. The note key supplies the rest:

```math
rcm = F(k; \mathrm{rcm}, pk, v, \rho), \qquad cm = H_{cm}(v, \rho, rcm, pk), \qquad hdr = (v \Vert 0^{13}) \oplus F(k; \mathrm{pad}, cm).
```

The memo $mem$ is encrypted in SIV mode, with a 128-bit tag, under a key derived from $k$. To *open* an output under $(pk, k)$, a wallet unmasks the header $hdr$, checks its zero bits and recomputes $cm$.

Let hid be the PRF advantage against $`H_{cm}`$ keyed by $rcm$. Let pkh be that against $`H_{pk}`$ keyed by $bl$, taken jointly with the nullifier's hash $`H_{nf}`$, which $bl$ also keys. Both are multi-key advantages, against all the keys in play at once. Let $\gamma$ be the largest probability of one commitment over $rcm$. Our figures model $`H_{cm}`$, which is [keyed BLAKE3](../systems/hash-modes.md), as a random function, and take $\gamma = 2^{-248}$. For a random $F$, at most a fraction $g' = 2\gamma + 2^{-244}$ of keys open any given $(pk, \rho, hdr, cm)$. By a Chernoff bound, that fails with probability $2^{-1969}$ in each of $2^{832}$ cases.

**Lemma S (notes under hidden keys).** Let $F$ be a random oracle. Let $n$ note keys be uniform and used only to make and open notes and memos and to derive $bl$, with every $rcm$ hidden. Then $(cm, hdr)$ looks uniform for each distinct $(pk, v, \rho)$ under a key, so does $mem$ for each distinct pair of commitment and text, and only what was made under a key opens under it. The error is at most

```math
S = \mathrm{hid} + (2q + n)\,n\,2^{-256} + q_D g' + \mathrm{CR} + n_{mem} 2^{-128},
```

where $`n_{mem}`$ counts pairs of memos under one key and attempts to forge one. Keys under which no note is made do not count toward $n$.

*Proof.* Answer openings from a table of what was made, and resample $F$ at the keys. The keys are then unused, so a query at one is a blind guess. A pair $(hdr, cm)$ that opens to a $(pk, v, \rho)$ in the table has that entry's $cm$ and, thanks to the zero bits, its $hdr$. Any other pair could open only through an $rcm$ that nobody has read. Finally, pads are read at distinct commitments or SIV tags. ∎

So while $k_j$ is hidden, In rejects a challenge pair beside any other $(hdr, cm)$, and a reused label shows only which values repeat.

The payer's own secrets are derived too. Its *host*, the computer that builds transactions, gets the randomness $r$ of a build by hashing fresh bytes $z$, a secret key $hk$ and a digest $V$ of what it is building. Call the build *hedged* if $hk$ is hidden or $z$ really is fresh. Hedged builds with distinct $(hk, z, V)$ have independent $r$, by Lemma H of the specification. The seed $\mu$ comes from the payer's outgoing viewing key $ovk$, the label, the address and a value $fs$, and a field $out$ holds $pk$ and a digest of the address, masked under $ovk$ and $fs$. With $fs = 0$ the payer keeps a record that it can read later. With a secret random $fs$ it keeps none.

A wallet may hand $dt$, under the name $dtk$, to a *detection server* that scans for it. The server learns $(d, \mu)$ for every payment to the wallet. But the note key also hashes $pk$, which does not come from $dt$, and so $pk$ can serve as a second secret. Below, an address's *body* holds $(d, sg, ek)$ and an account version, and its *fingerprint* is a hash of $pk$ and the body. From now on PRF is the advantage against the specification's keyed functions, for all hidden keys at once and summed over the layers of derivation.

**Theorem KE (detection key shown).** Let $F$ be a random oracle, and let payers' builds be hedged. Let $I$ be a set of addresses, each declared a member when it is issued, whose $bl_i$ are uniform and used only in $pk_i$ and in the nullifiers of notes paid to it. Let payments to $I$ come from honest payers with a hidden $ovk$ or $fs$, go through honest provers when made and when spent, and never be disclosed. Give the attacker every detection key and every body, but no $pk_i$ for $i \in I$. Then the fingerprints of $I$, and the $(hdr, cm, mem)$ of payments to $I$ with distinct labels, look uniform, and In on $I$ acts as Dec followed by a lookup among the payments made. The error is at most

```math
e_{KE} = \mathrm{PRF} + \mathrm{pkh} + 2S + (2\nu + n + m)(q + n_C)\,2^{-256}.
```

Here $n$ counts the note keys and the payers' secrets $hk$, $z$, $r$, $ovk$ and $fs$.

*Proof.* Make $r$, $\mu$ and the mask on $out$ uniform. This costs PRF, the term in $n$ for a query at a payer's secret, and the term in $m$ for a seed that repeats under one label. Make each $pk_i$ uniform, and with it the nullifiers under $bl_i$, and set aside the event that two addresses share both $d$ and $pk$. At issue, resample $G_K$ and the fingerprint's hash at inputs that hold $pk_i$ with $d_i$. The note keys for $I$ become private and uniform, one for each $(\mu, ad, i)$, so Lemma S applies. It takes $pk_i$ out of the commitments, and after that nothing reads it. A query names one $d$ and one $pk$, so a query at a resampled input, before or after the issue, has probability at most $`S + q\nu\,2^{-256}`$. ∎

Whoever pays an address knows its $pk$. That is why $I$ leaves out each $pk$ that the attacker sees through a corrupt payer, a payer's prover or $ovk$, a verifier to whom a payment is disclosed, or the prover of a spend. The quantum bound, a sketch, is much weaker: even for one note, with the compression function as an oracle, it reaches 1 at $2^{83}$ queries (Sections 4 and 5 of the companion page).

## 4. Labels

A nonce alone would be a poor label, since anyone could copy it into another transaction along with the ciphertext. A nullifier needs its owner's approval. So a label is a hash of $(0, nf, N, j)$, where $N$ is the cell's 24-byte nonce, derived from $r$, and $j$ is the action's position in the cell. A *mint*, or coinbase output, spends nothing. Its label, which is also its $\rho$, hashes a 1, the block's height and parent, and the mint's rank, amount and nonce.

Call an account *closed* if it is honest (Section 8 of the specification), none of its hosts or members is corrupt, and its signing devices approve only what its hosts build.

**Lemma U (labels).** Assume the specification's Theorem 2 (spend authority) and Theorem 4 (no nullifier is recorded twice).

1. Hedged builds with distinct $(hk, z, V)$ have distinct labels, except with probability $U = \mathrm{CR} + \sum_A n_A^2/2^{193}$. Here account $A$ builds $n_A$ cells, and all mints count as one account.
2. If a closed account's builds are hedged, then outside that event an accepted or verified action with the label of one of them carries that build's cell.
3. On one chain no label occurs twice, whoever signs.

*Proof.* (1) Nullifiers separate accounts, $j$ separates a cell's two labels, and the first byte separates mints. Within an account we rely on the uniform $N$ alone, since the nullifier of a *dummy*, a zero-value input used as padding, is a function of $(N, j)$. (2) The label fixes $(nf, N, j)$. The nullifier belongs to the account, so by Theorem 2 an approval of this transaction covers the action. The approved cell comes from a build and shows $N$, so by (1) it is this one. (3) This is rule C4 with Theorem 4. Mints differ in height or rank. ∎

Section 5 uses only part 3. Privacy uses part 2, which says when withholding answers at a label costs nothing. That part leaves out corrupt hosts and members, who know what the payer knows, and unmined transactions whose payer's keys later leak. It also leaves out mints. A sibling block can pay the same mint again with another $out$ and $mem$, or put its $(N, c)$ beside another commitment, which Dec accepts and In rejects.

## 5. Funds

Now give the attacker every host and every full viewing key. What protects a payment is the *device*, which holds the spending keys and recomputes each output before the user approves it (its rules D1 to D3).

Besides In, a wallet runs two more tests. Own finds change, whose note key comes from a key $chg$ and the label. Out reads the payer's records: it unmasks $out$, derives $\mu$, reads $d$ from the ciphertext and opens the note.

A user can also *disclose* one output to a verifier, in two ways. Handing over $(pk, k)$ lets the verifier open it. A *proof of delivery* is an address and a seed from which the verifier recomputes $c$ and $k$ as well. The chain's rules must list the address's account version as payable.

Parts (a) to (d) below concern the specification's events I6 to I8. Its Theorem 3 covers the rest of I8, the proofs of being a payer or owning an address.

**Theorem F (funds).** Assume collision resistance, DK3, and Theorems 1, 2 and 4 of the specification, which take each accepted proof's witness as given. The following hold, parts (c) and (d) up to the error of DK1 against attackers who know $dt$. If a shared account has a corrupt member, who can pick $dt$, the error is that of DK1 for keys so chosen. For MK with random oracles $F$ and $G$, Theorem C(b) gives both.

(a) *Credited notes are real.* Let the account be well formed, with a signature algorithm that the circuit accepts. If In or Own accepts a note, the account has an opening of it that meets the circuit's rule S1. Notes credited on one chain have distinct nullifiers and distinct leaves in the note tree, even under forged cell proofs or repeated randomness or nonces.

(b) *An output has one reading.* All acceptances of it, by In, Own, Out or a disclosure, agree on the value, $pk$, $k$ and the text. Own excludes In and Out. Only one account credits it, and only one $ovk$ reads it. Proofs of delivery agree on $(d, sg, ek)$, though they do not bind the account version.

(c) *Approved outputs are found.* Let an approved output be mined, and let wallets scan the whole of it themselves. Own finds it if it is the account's own. If it is a payment, In finds it provided that the fingerprint on the device's screen was that of an honest address, and Out finds it provided that $fs = 0$.

(d) *Disclosures are sound.* Only one $(pk, k)$ opens an output. If a proof of delivery verifies, with an honest address and a canonically encoded seed, then In accepts that output. Without those two conditions it may reject. Each payment that In credits to an address with a payable account version has such a proof.

(e) *[The full viewing key sees every spend](../../goals.md#z7).* A spend of a credited note publishes its one nullifier. If the account is honest, that nullifier appears only with approval.

*Proof.* (a) The zero bits give $`v < 2^{51}`$. Opening also checks that a fee deducted from the note is at most $v$, and that $v = 0$ at a mint, whose amount is public. It binds $\rho$ outside the circuit, and $\rho$ is a nullifier, recorded only once. A mint's leaf is marked as such, and holds its height and rank.

(b) The commitment binds $(v, \rho, rcm, pk)$, $rcm$ binds $k$, and $k$ binds either $(\mu, ad, d, pk)$ or $(chg, ad)$. Both at once would be a collision between $G$ and $F$. Further, $pk$ binds $(ow, bl)$, $bl$ binds the key that it comes from, and two keys $ovk$ would have to give one $\mu$. As in Theorem C(a), these steps need $F$ to resist collisions over its key as well as its input, and for $\mu$ on the bits that the seed keeps. The last claim is DK3.

(c) Device rules D1 and D2 fix every field through the signed hash of the transaction. For an own output, D3 recomputes $cm$ and $hdr$, though not the memo, and the circuit keeps the fee at most $v$. For a payment, the fingerprint fixes $pk$ and the body, and D3 recomputes $c$, with the KEM in force, as well as $k$, $cm$, $hdr$, $out$ and $mem$. So Dec gives $(d, \mu)$, and In derives $pk$ and $k$ and opens the note. Out repeats the computations of D3, with no error term.

(d) Uniqueness is (b). The address and seed give $c$, $k$, $cm$ and $hdr$, so In accepts as in (c). Conversely, Dec returns a seed that encrypts to $c$.

(e) This is Lemma N of the specification, with its Theorem 2. ∎

Since Out cannot fail, a decryption failure need not lose money. A payer who kept a record can hand over $(d, k)$. No later scan will find that note, so the payee sweeps it into a new one.

A record is no proof of delivery, because Out reads only the masked diversifier in $c$, and anyone with $ovk$ can write one. By D3 and (b), it does show an approved payment if the account is honest and the action spends one of its notes or dummies, which a mint never does. A record holds only 128 bits of the fingerprint, on which a malicious payee can find a collision in $2^{64}$ work, so it names a body only together with $c$.

## 6. Privacy of the delivery layer

In the specification's privacy game (its Section 8), the attacker submits pairs of requests with equal leakage $L$, and guesses which side is run. [The privacy theorem](../zero-knowledge/cell-privacy-theorem.md) treats that whole game. To isolate delivery, we make three changes, following steps 1, 4 and 8 of the sketch for the specification's Theorem 5: wallets have no cache, proofs are simulated, and the game aborts on a theft (I3). We also abort if an honest spend is blocked (I5). The attacker may request mints, and may have In, Dec, Own and Out run on outputs of its choice. All four are merged over wallets; otherwise Out would name the payer of a recorded payment. The rules are these.

- An output *agrees* if both sides give it the same whole address (or own account), value, text and choice of keeping a record. An issued address agrees if it has the same account.
- Revealed keys are fixed in advance. A corrupt host or member reveals the full viewing key and $hk$, and what it builds or approves must agree. Delegating a proof reveals the proving key $pak$.
- $L$ also includes classes, which diversifiers are equal, and the positions of all nullifiers and outputs that the attacker can place.
- Each address's $bl$, and each output's $(k, rcm, \mu)$, is declared *shown* or *hidden* when it is made. The attacker gets exactly the shown ones, so no revealed key, disclosure or corrupt prover may expose a hidden one. Whatever does not agree must be hidden, and a hidden payment must go to an issued address. A dummy input's secrets are shown exactly when $chg$ is revealed or its prover is corrupt.
- If the payee's $dt$ is revealed, the address must agree, and $c$ and $\mu$ stay real. The attacker then sees $\mu$, so only $pk$ protects the note key. The output counts as hidden exactly when the address's $bl$ is hidden and the attacker gets its body but never its $pk$. Such addresses are declared at issue, and form the set $I$ of Theorem KE.
- The oracles return $d$, the value and the text of an honest output. They return nothing at the label of one that does not agree, and Out returns nothing on another output at the label of a hidden one. As in Section 1, Dec returns an index in place of a hidden seed.

The term PRF includes the circuit's hashes, as does $e_P$ in Section 1 of the privacy theorem. Three secrets each key two hashes, and we take each pair jointly: the nullifier key $nk$ keys $`H_{ow}`$ and $`H_{nf}`$, $rcm$ keys $`H_{cm}`$ and $`H_{nf}`$, and $bl$ keys $`H_{pk}`$ and $`H_{nf}`$. These are idealized assumptions, which a random oracle meets.

**Theorem P (privacy of delivery).** Let the KEM have seeds of $s$ bits and carry $d$ as $x = d \oplus M(\mu, ad)$, as MK does with $s = 256$ and the specification's L34 with $s = 247$. Let $F$ be a random oracle under the keys $r$, $fs$ and $k$, and let every build be hedged unless its $V$ is wholly shown. Then the addresses, and the cells' nullifiers, nonces and outputs (the specification's *effecting sections*), can be simulated from $L$ and the objects that agree, with error at most

```math
2\,\mathrm{PRF} + U + e_{DK} + S + q_D (g' + 2^{12-s}) + e_{KE} + qn\,2^{-256} + q_1 n\,2^{-192} + D D_1 2^{-129} + 2^{-753}.
```

Here $n$ counts the values $hk$, $z$, $r$, $fs$ and $k$, $q_D$ includes runs of Own and Out, and $D$ includes diversifiers that were drawn and discarded. In $`e_{KE}`$ the term in $m$, for a repeated seed, has $2^{-s}$ in place of $2^{-256}$. The bound is for one side of the game. One simulation serves both sides, so the attacker's probabilities of outputting 1 differ by at most twice the bound.

*Proof.* We work from the keys down to the outputs.

1. By Lemma H, make $r$ uniform, and with it the nonces, the order of actions, the fillers' randomness and $fs$. Then $V$ is unused. We bound a query at the input of $r$ after the next step.
2. Make the unrevealed keys uniform, one layer of derivation at a time. The account's view seed enters $pak$ only under other tags. A query at the input of a hedged $r$ must now guess a uniform $hk$ or $z$, which the term $`qn\,2^{-256}`$ covers.
3. The labels of hidden outputs are unique by Lemma U(1), unless the attacker guessed a nonce. So a hidden $chg$ makes own note keys and dummies' secrets uniform, and a hidden $ovk$ or $fs$ does the same for $\mu$ and the mask on $out$. A malicious payee gets only its own seed.
4. A hidden $nk$ makes $ow$ uniform, and the nullifiers too, one for each leaf.
5. Where the key that derives $d$ and $bl$ is hidden, they become uniform, up to repeats of $d$ in a wallet. Then $pk$ is uniform wherever $bl$ is hidden.
6. Where $dt$ is hidden, apply DK2′, answering both Dec and In through its Dec. The hidden payments are the challenges, credited from a table, and the reduction builds the shown ones. Where $dt$ is revealed, apply Theorem KE.
7. Apply Lemma S to the hidden outputs. At the attacker's labels, Own and Out meet a shown key or one with no note. For Own that key is uniform, and a run costs $g'$. For Out under a hidden $ovk$, what is uniform is the seed, and $k = G_K(\mu, ad, x \oplus M(\mu, ad), pk)$. Fix $(pk, \rho, hdr, cm)$, $ad$ and $x$. Distinct seeds give independent uniform keys, so by a Chernoff bound at most a fraction $2g' + 2^{12-s}$ of the seeds give a key that opens, except with probability $2^{-1969}$ in each of $2^{1216}$ cases. Until such a run accepts, nothing reads its seed, so that fraction is its cost. The term $q_D g'$ of $S$ pays one $g'$, and the term after $S$ the rest. The last term of the bound is the exception, summed over the cases.
8. Where $nk$ is revealed, a nullifier outside $L$ has a hidden $rcm$ or $bl$. It becomes uniform in step 3, 5 or 7, by the joint assumption.

Hidden objects are now uniform or filler. The rest is one function of the nullifier, the nonce, $\mu$ or $k$, and the request, and merged answers name addresses but never wallets. ∎

Within this game, the theorem gives [unlinkable addresses](../../goals.md#z4) across classes, [crediting that reveals nothing](../../goals.md#z16), [harmless reuse of addresses](../../goals.md#z20), [anonymous payers](../../goals.md#z21) and [uniform actions](../../goals.md#z27). It also makes [outgoing records optional and invisible](../../goals.md#z22). That needs a fresh $z$ if the attacker has $hk$. A host that was given no $hk$ derives a substitute from the full viewing key, and then the same goes for an attacker with that key.

The game leaves out timing, copied mints and the privacy of memos against a prover, and some things do show. A wallet that reacts to a payment identifies itself, so what it downloads must not depend on what it finds. A cell's first output is always the builder's own, so the payee of a one-cell transaction knows that it is the only shielded payee. A detection server groups arrivals by wallet, and one that serves all wallets recognizes filler.

## 7. Limits and open problems

MK leaves the addresses of one class linkable. [A diversified KEM](lwe-diversified-addresses.md) gives every address a class of its own.

Several terms of Theorem P do not depend on hash queries. The term for repeated diversifiers reaches 1/2 when one wallet has issued $2^{64}$ addresses. With MK at the counts of Section 2, decryption failures among the payments give $2^{-43.8}$. Each copy of $S$ charges $2^{-64}$ for $2^{64}$ altered memos, repeated labels give $2^{-65}$ at $2^{64}$ cells, and $2^{128}$ trials with MK give $2^{-113.5}$ in all. These figures are for one side, and leave out the lattice term. On the rough rule of Section 2, that many trials take it above 1 at $2^{64}$ wallets.

Three problems are open. Can keys be revealed adaptively, so that an unrecorded payment is proved private against a later theft of the payer's keys? Can the terms for many keys be made tight? And what sizes would reach [profile P2](../quantum-proofs/quantum-oracle-kit.md), about $2^{128}$ quantum queries?
