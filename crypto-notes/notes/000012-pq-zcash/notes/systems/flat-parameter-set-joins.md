# Supplement: further savings and options for the flat design's format

This page continues [the flat design's joint format](flat-parameter-set.md), which we call the main page. The flat design is a shielded ledger with no recursion. A wallet uploads one hash-based proof per payment, and only seven of its digests stay on chain, where validators derive every challenge from them. On the main page's set A the upload is 288 kB. How much more can come off, and at what price?

Most of the circuit does two jobs. It verifies a hash-based signature, and it shows for each past epoch that the payment's notes were not spent then. Both can be made cheaper. A plain circuit walks every hash chain of the signature at full length, although a verifier needs only about half of those steps. Laying the chains end to end on a *tape* recovers much of the waste, with no change to the signer. Longer epochs leave fewer of them to prove. The third idea works on the proof system itself, with a longer code. Each is priced alone.

| Change | Saves | Price | Section |
| --- | --- | --- | --- |
| Pack the signature's chains on a tape | 22 kB | A signature may not fit (probability about $2^{-200}$ for an ideal hash) | 1 |
| Double the length of an epoch | 22 kB | Retries stay linkable for longer, and validators store more | 2 |
| Use a longer code, on 32-bit symbols | 23–32 kB | The prover encodes up to twice as much, and grinds 1.6 times as long | 3 |

The remaining sections show how the format's sizes and bounds move with the parameters, and compose it with other results in these notes.

Rules F1 to F9, Lemmas 1 to 5, Theorems 1 to 3 and any unexplained notation are the main page's. Theorem 1 bounds classical attackers on safety. Theorems 2 (quantum attackers) and 3 (privacy) are sketches, and so is every claim here that carries them to a variant. Sets U and C have shorter digests than A, and set W is [the set of the quantum theorem](../quantum-proofs/quantum-ledger-reductions-set.md), our point of comparison. Security figures are for ideal oracles, and are rounded down.

Unless we say otherwise, sizes are for two inputs and the *standard signer*, SLH-DSA-128f, in the chain's twentieth year. A proof then has room for $K=256$ epochs of $2^{15}$ blocks. *Our signer* is the set S0 of [our hash-based signer](../signing/hash-signer-many-keys.md), with which set A uploads 195 kB. Measured sizes come from the prototype of the wallet proof in Section 1 of the main page, and computed ones from [these scripts](../../code/systems/flat-parameter-set-joins/README.md). The 288 and 195 kB are computed, and the prototype uploads 286.6 and 194.1.

## 1. Packing the signature's chains on a tape

An SLH-DSA-128f signature has 22 layers of 35 hash chains, 770 in all. Each chain has a digit $d$ between 0 and 15, and the verifier hashes the chain's 16-byte word of the signature $15-d$ times. The signature is secret, so the circuit's shape cannot depend on the digits. The plain circuit gives every chain a *strip* of 15 hash calls, and so spends 11,550 of [the signature's 11,963 calls](flat-ledger-theorems-details.md) on chains. About half of them idle.

Lay the chains end to end instead. Three chains with the digits 5, 3 and 9 need 10, 12 and 6 calls, and fit in two strips.

```
strip 0   x x x x x x x x x x y y y y y
strip 1   y y y y y y y z z z z z z . .
```

In general a strip holds the tail of a chain from the strip before, one whole chain in its *slot* A, perhaps some idle calls, and the head of another chain in its slot B. Three secret marks $p_1\le p_2\le p_3$ say where these parts meet. A small routing network then carries each slot to that chain's place in the signature. The network can be small because a chain's position on the tape stays close to a schedule that is fixed in advance.

With 560 strips in place of 770, and 18 more for the networks, nearly every signature fits. In [the prototype](../../code/short-proofs/shorter-proofs-priced/payment-build) this [cuts](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) the upload by 22.4 kB, from 286.6 to 264.2. Wallets and relays lose no time: [we measure](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 0.59 s for the wallet and 5.8 ms for a relay, against 0.60 s and 6.1 ms.

Routing is a familiar tool in proof systems, as in the STARK of [Ben-Sasson, Bentov, Horesh and Riabzev](https://eprint.iacr.org/2018/046), and [Arun and Setty](https://eprint.iacr.org/2024/1605) avoid paying for the idle parts of a circuit in folding schemes. If the signer may change, one can instead fix the sum of the digits, as [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778) do in SPHINCS+C, and as [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) do for signatures that will be verified in proofs. The tape keeps the standard signer.

### The constraints

These replace the chains in Section S1 of [the supplement to the ledger's theorems](flat-ledger-theorems-details.md). Everything else there stays, including its gadgets. Sums are XOR. A product of a bit and a word is a row function of degree 2, and copies are tied by linear equations. The letters, the names (T1) to (T4) of the constraints and this sense of *strip* are local.

Number the chains $`i=35\cdot\mathrm{layer}+\mathrm{position}<770`$, from the lowest layer. A *label* is a word that holds a chain's address, a 4-bit digit and a *live* bit. A triple $(w,w^{+},a)$ is *true* if steps $d,\ldots,14$ take $w$ to $w^{+}$ at the address of the label $a$, where $d$ is its digit.

Chain $i$ has the triple $\tau_i$. It consists of the chain's word of the signature, the word that the hash of the layer's chain ends reads for it, and the label with its address, its digit $d_i$ and live bit 1. As in S1, digits 0 to 31 are tied to the node below, and digits 32 to 34 to the checksum. The task is to show that every $\tau_i$ is true.

There are $\mathsf{G}$ routing networks, and the schedule moves on to the next one every $\mathsf{b}$ chains, with offset $\mathsf{o}$. We consider $(\mathsf{G},\mathsf{b},\mathsf{o})=(18,45,45)$, the tape above; $(18,45,43)$, the same with a second offset; and $(16,50,42)$, a tighter tape.

**Strips.** Each strip $q\le 31\mathsf{G}+1$ has calls $s=0,\ldots,14$ with outputs $O_s$. It has free words $w_A,w_B$, and free labels $a_A,a_B$ with live bit 1 and digits $d_A,d_B$. Its three marks are written in unary by free bits $`\mathsf{g}_{f,s}`$, for $f=1,2,3$ and $s\le 15$, with $`\mathsf{g}_{f,15}=1`$ and $`\mathsf{g}_{f,-1}=0`$. Put $`e_{f,s}=\mathsf{g}_{f,s}+\mathsf{g}_{f,s-1}`$, which points at mark $f$, and $`z_s=e_{1,s}e_{2,s}`$, which signals that slot A takes no calls. A prime denotes strip $q+1$. The values $a_C$ and $`O_{-1}`$ are the $a_B$ and $`x_{15}`$ of strip $q-1$. Values from a strip that does not exist are free.

- **(T1)** The marks are in order: $`\mathsf{g}_{f,s}(1+\mathsf{g}_{f,s+1})=0`$, and, bit by bit, $`\mathsf{g}_2\le\mathsf{g}_1`$, $`\mathsf{g}_3\le\mathsf{g}_2`$ and $`\mathsf{g}_3\le\mathsf{g}'_1`$.
- **(T2)** The marks agree with the digits: $`e_{1,s}(H_s^A+d_A)=e_{3,s}(H_s^B+d_B)=0`$ for $s\le 15$. Here, with 4-bit constants $[\cdot]$, the step numbers of the three parts are $`H_s^C=\sum_{p\ge s}[15-p+s]e_{1,p}`$, $`H_s^A=\sum_{p\ge s}[15-p+s]e_{2,p}`$ and $`H_s^B=\sum_{p\le s}[s-p]e'_{1,p}`$.
- **(T3)** Each call starts a chain or continues the last call: $`x_s=(e_{1,s}+z_s)w_A+e_{3,s}w_B+(1+e_{1,s}+z_s+e_{3,s})O_{s-1}`$ for $s\le 15$. Call $s$ is the chain step on the key's seed, with input $x_s$, the address in $`(1+\mathsf{g}_{1,s})a_C+(\mathsf{g}_{1,s}+\mathsf{g}_{3,s})a_A+\mathsf{g}_{3,s}a_B`$, and the step number $`H_s^C+\mathsf{g}_{1,s}(H_s^C+H_s^A)+\mathsf{g}_{3,s}(H_s^A+H_s^B)`$.

**Slots.** Each strip $q\le 31\mathsf{G}$ offers two triples, in this order:

```math
A=\Big(w_A,\ \sum_s(e_{2,s}+z_s)O_{s-1}+\big(\sum_sz_s\big)w_A,\ a_A\Big),\qquad B=\Big(w_B,\ \sum_se'_{1,s}O'_{s-1},\ a_B\Big).
```

**Networks.** Network $`g<\mathsf{G}`$ reads, in order, the slots of its *group*, the strips $31g,\ldots,31g+30$, and then two zero triples. The last group has strip $31\mathsf{G}$ in place of the zeros. These 64 inputs form 8 blocks $u$ of 8. Stage 1 gives values $(u,r)$, for $`r<8`$, from the slots of block $u$. Stage 2 gives outputs $8j+r$, for $`j<16`$, from the values $(u,r)$ with $`u<8`$. Each value or output is the sum of its 8 inputs times 8 free bits, the same bits for all three words. Each of these bits times the XOR of those before it is 0.

- **(T4)** Every chain comes from one of two networks. With $n_i=\lfloor(i+\mathsf{o})/\mathsf{b}\rfloor$, the triple $\tau_i$ is the sum of output $i+\mathsf{o}-\mathsf{b}g$ of network $g$, over those $`g\in\{n_i-1,n_i\}`$ with $`0\le g<\mathsf{G}`$.

**Greedy placement.** The honest prover starts at strip $q=0$ and position $p=0$, with slot A free, and takes the chains in order.

1. If $`q<31(n_i-1)`$, the prover is ahead of the schedule. It moves to that strip, with $p=0$ and A free.
2. If strip $q$ lies past group $\min(n_i,\mathsf{G}-1)$, the signature *misfits*.
3. If A is free and $p\le d_i$, chain $i$ takes A, and $p$ grows by $15-d_i$.
4. Otherwise chain $i$ takes B. The prover moves to strip $q+1$, with A free and $\max(p-d_i,0)$ in place of $p$.

A signature *fits* if all its chains are placed.

**Lemma (tape).** Let the statement pass the validator's tests. (a) Bits that meet all the equations give a witness, so the standard verifier Ver accepts its signature. (b) A witness whose fields are in range and whose signature fits gives such bits, in one fixed shape.

*Proof.* (a) Take a strip $q\le 31\mathsf{G}$. By (T1), $`\mathsf{g}_{f,s}`$ is 1 exactly when $s\ge p_f$, for marks $p_1\le p_2\le p_3\le 15$ with $`p'_1\le p_3`$. So $e_f$ has its only 1 at $p_f$, and $z$ is $e_1$ if $p_1=p_2$ and 0 otherwise. (T2) gives $d_A=15-p_2+p_1$ and $`d_B=p_3-p'_1`$. By (T3) the calls are as follows.

| Calls | Label | Step number |
| --- | --- | --- |
| $`s<p_1`$ | $a_C$ | $15-p_1+s$ |
| $`p_1\le s<p_2`$ | $a_A$ | $15-p_2+s$ |
| $s\ge p_3$ | $a_B$ | $`s-p'_1`$ |

Each input is $`x_s=O_{s-1}`$, except that $`x_{p_3}=w_B`$ and, if $`p_1<p_2`$, $`x_{p_1}=w_A`$.

If $`p_1<p_2`$, calls $p_1,\ldots,p_2-1$ walk $w_A$ through steps $d_A,\ldots,14$, and slot A holds their result $`O_{p_2-1}`$. Otherwise $d_A=15$, and slot A holds $w_A$. Calls $p_3,\ldots,14$ walk $w_B$ through steps $`d_B,\ldots,14-p'_1`$ to $`x_{15}=O'_{-1}`$. Calls $`0,\ldots,p'_1-1`$ of the next strip, which read no value of the strip after it, add steps $`15-p'_1,\ldots,14`$ at the same address, and slot B holds their result $`O'_{p'_1-1}`$. So every slot is true.

Among the 8 bits that make a choice in a network, a second 1 would give the product 1. So each output is either 0 or a slot, whose live bit is 1. As $\tau_i$ has live bit 1, one term of (T4) is a slot, and the other, if there is one, is 0. So $\tau_i$ is true. This is all that Lemma R of Section S1, on the correctness of the plain circuit, uses of a chain.

(b) In each strip let $p_1$ be the value of $p$ on arrival, or 0 if the strip is never reached. Let $p_2$ be its value after A is taken, or else $p_1$. Let $p_3=\max(p_2,d_i)$ if chain $i$ takes B, or else 15. Past the last strip take $`p'_1=0`$. Empty slots take the digit 15, which is consistent because $`p'_1=0`$ after an empty B. Idle calls are computed honestly. Then (T1) to (T3) hold.

Chain $i$ lies in group $n_i-1$ or $n_i$, its output number is below $2\mathsf{b}\le 128$, and each output of a network serves one chain. Slots are taken in order, so the chains of a block are consecutive. There are at most 8 of them, so their output numbers $8j+r$ differ in $r$. Let the value $(u,r)$ pick the chain's slot, let output $8j+r$ pick $u$, and set the other bits to 0. The rest is Lemma R. ∎

That a type's tables are these constraints is part of the hypothesis of correct circuits. [A model on words](../../code/short-proofs/shorter-proofs-priced/signature-tape/rows.py) tests the marks and slots, and [the prototype's tests](../../code/short-proofs/shorter-proofs-priced/payment-build/tests.out) compare its tables with a direct checker.

### Signatures that do not fit

The constraints imply Ver, so a forger gains nothing from the tape. The new risk is that an honest signature misfits, and its owner cannot pay. If the 704 message digits are independent and uniform, with their checksums, [we compute](../../code/short-proofs/shorter-proofs-priced/signature-tape) a misfit probability of $2^{-199.8}$ on the first tape. It is $2^{-207.8}$ with the second offset, and $2^{-67.9}$ on the tighter tape.

An attacker who can influence the messages gains little, because the digits depend on a message only through the index that it selects in the hypertree. There are $2^{66}$ indices, and on the first tape nearly every key fits at all of them. Let $\mathsf{mis}$ be the probability, over key generation, that some index misfits. Let $`\mathsf{cor}_S`$ be the largest probability, over key generation, of a misfit on a fixed message.

The constraints do not test the greedy order, so they do not imply that a signature fits. The relation's clause 4, the forgery event Forge and the refutation Ref therefore keep Ver. Only the host, the computer that makes the proof, tests Ver′, which is Ver together with fit. A payment with no real input is signed under a throwaway key, which the host derives from the message as $G(hk,\cdot,\theta,m)$. This follows Theorem K4 of [the page on set W](../quantum-proofs/quantum-ledger-reductions-set.md), on signers that may refuse.

**Lemma 6 (the ledger with a tape).** With these changes, the events Sup, Dbl, Dev, Thf, Lost and Stop keep the bounds of set A. Let the $U$ accounts be fixed in advance.

- The bounds on freezing (Frz) and on Restore gain $`U\,\mathsf{mis}+T\,\mathsf{cor}_S`$. In Theorem 2 the second term is $`(2T+1)^2\mathsf{cor}_S`$.
- (A sketch.) The privacy games behind Theorem 3, those of [the flat ledger's Theorem B](flat-ledger-theorems.md) and of [its quantum versions](../quantum-proofs/quantum-ledger-privacy.md) B1 and B2, halt at the first refusal. Their bounds gain $`U\,\mathsf{mis}+C_k\,\mathsf{cor}_S`$, where $C_k$ bounds the number of planned payments.

If the attacker may instead choose accounts after seeing their seed, it can search for a bad key, and classically $`T\,\mathsf{mis}`$ replaces $`U\,\mathsf{mis}`$. In Theorem 2 the term is then $`(2q+\sqrt{q_c+1})^2\mathsf{mis}`$, for $q$ superposed and $q_c$ classical queries that ask for keys.

*Proof.* The digits depend only on the key and the index, so Ver′ accepts every signature of a key with no misfitting index. Each key comes from its own answers of $G$. For throwaway keys, the answers for each $(hk,\theta,m)$ give a misfit with probability at most $`\mathsf{cor}_S`$, and we apply the search bound from the proof of Theorem K4. The same bound covers chosen accounts. Outside these two events, the runs are those of a signer that never refuses. For privacy we follow the sketch after Theorem K4. That sketch assumes that no blinding value $bl$ is disclosed, since the messages may then depend on the account's key. The tape needs no such hypothesis. An account's key refuses only if it has a misfitting index, whatever the messages are. A throwaway key is a fresh answer of $G$ under $hk$, which stays closed while the view root $vr$ does, and it is drawn after its $m$. ∎

So supply integrity and spend authority need no new assumption. Freezing, restoring and privacy also rest on $\mathsf{mis}$ and $`\mathsf{cor}_S`$, which we can evaluate only for an ideal hash. On the first tape they are at most $2^{-133.8}$ and $2^{-199.8}$. Then $`U\,\mathsf{mis}`$ is about $2^{-104}$ for $2^{30}$ accounts, and the quantum term is $2^{-62.6}$ at $2^{63}$ queries and the standard load of Section 6, where $T=2^{67.6}$ ([script](../../code/systems/flat-parameter-set-joins/tape.py)). So none of our figures moves, provided that the block proof keeps set A's error of $2^{-133}$, which the main page computes only without the tape. With chosen accounts the quantum term on $\mathsf{mis}$ is $2^{-5.8}$ at $2^{63}$ queries.

The same script gives 256 kB for the tighter tape, but between 5% and 16% of keys then have an index that misfits. What remains is Theorem K4 and its sketch for privacy, whose term reaches $2^{-20}$ at about $2^{48}$ planned payments.

A refusal does not cancel an approval. A signature that misfits is still valid, and a delegated prover who holds it may be able to place its chains in another order. So a payment that the host redoes after a refusal must share a real or transparent input with the refused one. Then only one of the two can be mined.

## 2. Longer epochs

A note has a new nullifier in each epoch, and a payment proves that none of the past ones was published. With epochs twice as long, the upload grows about half as fast ([script](../../code/systems/flat-parameter-set-joins/eras.py)). The pruning lemma, Lemma 1 of [the flat ledger's theorems](flat-ledger-theorems.md), allows any epoch length $E\ge\gamma+\Lambda$, the lag plus an anchor's life. Epoch trees of arity 2 or 3 gain a level. Capping the chain at 511 epochs, in place of 1,023, keeps the number of transactions within the standard load of Section 6.

| Blocks per epoch | $2^{15}$ | $2^{16}$ |
| --- | --- | --- |
| Upload in years 10, 20, 40 (kB) | 265, 288, 335 | 254, 266, 290 |
| The same with our signer | 164, 195, 249 | 149, 165, 197 |
| Days that a nullifier stays in use: mean, greatest | 18, 32 | 32, 61 |
| Nullifiers held by a validator, at 910 payments per block: mean, peak (GB) | 1.2, 2.2 | 2.2, 4.1 |
| The peak if every block is flooded (GB) | 20 | 37 |
| Tops in year 20, at 38 of 64 bytes for each epoch (MB) | 0.6 | 0.3 |

Nothing of a new kind leaks, but two attempts to spend one note show the same nullifier for longer. Closing an epoch also takes twice the hashing, within the same lag.

These figures are for a chain with long epochs from genesis. A switch in year 10 would give 277 kB in year 20 and 301 kB in year 40. Such an upgrade deepens the note tree from $10+29$ to $10+30$ levels, and new payments may cite only anchors from the upgrade on. It moves the timing and the height of the tops, so it must meet the conditions of Lemma 4. That lemma treats safety only, with a sketch for quantum attackers, and privacy across such an upgrade is open.

## 3. A longer code on 32-bit symbols

A Reed–Solomon code over $`\mathbb{F}_{2^{16}}`$ has only $2^{16}$ points to use. Over $`\mathbb{F}_{2^{32}}`$ the code can be longer, so that each opened column is worth more and fewer need opening. The prover has more to encode and hash.

The reductions pay too, since their running time grows with the number of points. With 60-byte commitments and the basic extractor, doubling the points takes set A from 120.2 to 119.7 classical bits. One more bit of grinding in the first round restores this, but leaves some quantum figures as much as 0.7 below W's. So the two variants below grind 19 bits, in place of 18, in each of the first six rounds ([sizes](../../code/systems/flat-parameter-set-joins/wide_symbols.py), [quantum figures](../../code/systems/flat-parameter-set-joins/wide_symbols_quantum.py)).

| | Points | Columns opened | Encoded table | Saves | Saves with our signer | Matches W's quantum figures if |
| --- | --- | --- | --- | --- | --- | --- |
| F4 | $2^{16}$ | 59 | 163 MB | | | |
| Xa | 110,592 | 41 | 276 MB | 23 kB | 11 kB | with 60-byte commitments, no proof type ever admitted opens more than 41 columns |
| Xb | $2^{17}$ | 37 | 327 MB | 32 kB | 13 kB | commitments have 61 bytes from genesis, as in the format |

With our signer, [the prototype](../../code/short-proofs/shorter-proofs-priced/payment-build) on $2^{17}$ points [uploads](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) 181.6 kB, against 194.1, and the wallet [takes](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 0.60 s, against 0.41.

The last column makes two further assumptions. The first is that every type ever admitted grinds 19 bits in those six rounds, because the quantum bound takes $\ell$ at its largest over types. A chain that meets the column but has also admitted a type that grinds 18 bits, as F4's do, falls up to 0.5 below W's figures on Xa, and 0.2 on Xb. The second is that honest work stays at $2^{26}$ steps per transaction. If the slower prover raises it by half, clause (b) for Xb gives 44.1 on R at $2^{-20}$, against W's 44.3.

The variants change F4 as follows. In the letters of [the random-modulus test](../short-proofs/random-modulus-rows.md), the symbols lie in $`B=\mathbb{F}_{2^{32}}`$, so that $\beta=32$ and $c=4$, and we take $j_0=8$. The strata are 54 or 64 cosets of one $`\mathbb{F}_2`$-subspace of $B$, which has 2,048 points and contains all the roots of $\sigma$, an additive polynomial such as $X^4+X$ or $X^8+X^4+X^2+X$. The first message holds one Merkle node for each stratum. A type takes one of these tuples, with $t'=k_0-1604$.

| | $\ell$ | $\mu$ | $k_0$ | $t$ | $A$ | $\rho$ | $\mathsf{s}$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Xa | 110,592 | 4 | 1,619 | 30 | 8,412 | 1,305 | 697 |
| Xa | 110,592 | 8 | 1,615 | 41 | 16,791 | 1,892 | 1,010 |
| Xb | $2^{17}$ | 4 | 1,619 | 29 | 9,123 | 1,271 | 679 |
| Xb | $2^{17}$ | 8 | 1,614 | 37 | 16,232 | 2,175 | 1,161 |

The prototype runs the third tuple with $k_0=1{,}620$, $\rho=1{,}272$ and $\mathsf{s}=680$. That tuple meets the conditions on sizes in the proof below, and [its errors](../../code/short-proofs/shorter-proofs-priced/payment-build/errors.out) reach the same levels.

**Lemma 7 (32-bit symbols).** On these tuples the round errors of the main page's Section 4 still hold. Lemma 2 holds, Lemma 3 holds with $\Delta=k+29$, and Theorem 1 holds with these $\ell$, $A$, $\Delta$ and $b_i$, for any block proof that meets F6 for this Check.

*Proof.* Theorems 1 and 2 and Lemmas 3 and 4 of the test are stated for any $B$. The inner protocol works over $`\mathbb{F}_2`$ and $`\mathbb{F}_{2^{128}}`$, so it is still sound for arrays, with the same errors in rounds 2 to 5. For rounds 1, 6 and 7 [the script for sizes](../../code/systems/flat-parameter-set-joins/wide_symbols.py) evaluates Theorem 2 there in exact arithmetic, with $\binom{\ell}{8}2^{-256}\le 2^{-127}$ for its $`\epsilon_{-}`$, and finds at least 119.5, 116 and 111.5 bits.

In the proof of Lemma 3, the degree $2c-1$ of $`D^{*}`$ falls from 15 to 7, and the number $j_0-1$ of unfitted columns from 33 to 7. So $\Delta=k+2(7+7)+1$, and each tuple has $A\ge\Delta$.

A challenge is refused with probability at most $\ell/2^{128}$ in round 1, and $2^{32}/(2^{128}-2^{32})<2^{-95.9}$ in round 6, by Section 5 of the test. With $2^{-95.9}$ in place of $2^{-111.9}$, the $2^{b_i+11}$ points in the proof of Lemma 2 still all fail with probability at most $e^{-2047}$. The conditions for hiding hold as well: $2\mathsf{s}+t\le k$, $t\le\mu t'$, $t\le k_0-128$, and points of distinct strata have distinct images under $\sigma$, because their difference is not a root. The proof of Theorem 1 reads the wallet proof only through (CK), (CK+), these errors and completeness on plain challenges. ∎

For Xb, [Lean](../../lean/short-proofs/random-modulus-rows/) checks the three errors (`rows32_hold`, and `rowBuilt_holds` for the prototype's tuple) and column knowledge with these constants (`modulus_row_knowledge_b32`), in the model described on the main page. With 61-byte commitments and the basic extractor, set A has 122.3 bits on Xa and 122.1 on Xb. These figures, like the last column of this section's first table, take the block proof's error at set A's $2^{-133}$, which the main page computes only on 16-bit symbols. The sketches of Theorems 2 and 3 apply with the new $\ell$ and with Merkle paths one level longer.

## 4. More inputs

A payment has one signature, but each input proves its own history. In year 20 an input costs about 24 kB, and in year 40 about twice that. [We estimate](../../code/systems/flat-parameter-set-joins/classes.py) these uploads on set A, in kB.

| Inputs | 2 | 4 | 8 | 16 |
| --- | --- | --- | --- | --- |
| Year 20 | 288 | 336 | 438 | 628 |
| Year 40 | 335 | 429 | 624 | 1,000 |
| Year 20, our signer | 195 | 250 | 352 | 542 |

## 5. Why commitments have 61 bytes

Set W truncates note commitments to $\omega=60$ bytes. The format takes 61, which adds one on-chain byte per new note and nothing to the upload. It is also the most that fits, since a 64-byte leaf of the note tree holds two bytes of epoch and a constant byte as well. The width is fixed at genesis.

Rewinding squares the attacker's work, so a hash that resists collisions up to $2^{4\omega}$ supports about $2\omega$ bits. One byte is therefore worth two bits, for as long as the commitment is the narrowest part. At 61 bytes we take the collision assumption at work $2^{244}$.

The table gives classical bits for the two extractors of Theorem 1. The late one rests on Lemma 3, and on A and U it takes collisions on their 64-byte proof nodes at the generic cost ([60 bytes](../../code/systems/flat-parameter-set/classical_cells.py), [61 bytes](../../code/systems/flat-parameter-set-joins/wide_commitments.py)). The rows for U and C take the further assumptions on the hash that the main page states.

| Set | 60 bytes, basic | 61 bytes, basic | 60 bytes, late | 61 bytes, late |
| --- | --- | --- | --- | --- |
| A | 120.2 | 122.1 | 122.1 | 123.9 |
| U | 119.4 | 121.4 | 121.3 | 123.2 |
| C | 118.0 | 119.8 | 120.3 | 120.4 |

So on A and U, two bytes per payment buy as much as the better extractor does. On C it takes four, since the basic extractor reaches 120.3 only if the first digest also grows from 30 to 32 bytes. Set W would gain as much from the byte as A does. The classical figures at probability $2^{-20}$ do not move.

The extra byte also keeps the variant Xb of Section 3 available. The table does not carry over to [the block proof with hidden openings](../short-proofs/hidden-opening-block-proofs.md), whose own bound stops at [121.8 bits](../../code/short-proofs/hidden-opening-block-proofs/digits.out).

## 6. The quantum bound under other loads

To get figures from Theorem 2, we put in the collision and collapsing advantages of an ideal hash. Section S20 of [the page on set W](../quantum-proofs/quantum-ledger-reductions-set.md) offers four such hash bounds: R and Y for a random function, and M and M₂ for a sponge.

The reduction runs the honest parties too, so the figures also depend on an estimate of their work. The standard load is $2^{38}$ transactions of $2^{26}$ steps each, where a step costs 8 units to run reversibly. It counts signing, proving and validation, and [a count on W's programs](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) comes to $2^{24.6}$ steps. Counting wallets' scans and mining as well [can lower the figures or make them vacuous](../quantum-proofs/flat-ledger-quantum-variants.md).

The main page finds that set A does as well as W at that load. This survives heavier loads and smaller probabilities. The table gives $\log_2$ of the number of queries at which the bound reaches the stated probability, with 60-byte commitments on both sets ([script](../../code/systems/flat-parameter-set-joins/side_cells.py)). Clause (a) covers inflation, double spends and altered payments. Clause (b) adds theft, loss and freezing, and is shown without its term $\varepsilon_u$, which holds the signer's and the KEM's failures.

| Hash bound | Load | Probability | W (a) | A (a) | W (b) | A (b) |
| --- | --- | --- | --- | --- | --- | --- |
| R | standard | 1/2 | 63.4 | 63.6 | 63.3 | 63.5 |
| R | $2^{28}$ steps | 1/2 | 63.0 | 63.3 | 62.9 | 63.2 |
| R | 512 units | 1/2 | 60.4 | 60.5 | 60.3 | 60.4 |
| R | standard | $2^{-20}$ | 44.4 | 44.4 | 44.3 | 44.3 |
| M₂ | standard | $2^{-20}$ | 53.9 | 54.0 | 52.2 | 52.6 |
| lesser of Y, M | 64 units | $2^{-20}$ | 53.7 | 53.9 | 50.8 | 50.9 |
| lesser of Y, M | standard | $2^{-30}$ | 48.6 | 48.8 | 45.4 | 45.6 |

Heavier loads also raise the least value of the bound, below which it gives no figure. With 64 units it is about $2^{-25}$ for W and $2^{-26}$ for A, on Y or M. With 512 units it is about $2^{-16}$ and $2^{-17}$, on R.

Set U does not keep up. With its 40-byte digests R is vacuous, M₂ passes 1/2 before $2^{30}$ queries, and clause (a) in the last row falls to 45.6, or 44.5 with keyed epoch trees. With 41-byte digests and unkeyed trees it gives 53.9 and 48.5 in the last two rows, level with W. But at the standard load R is still vacuous, and M₂ reaches 1/2 at only 32.4.

**A simpler encrypted witness for short keys.** For the quantum reduction's sake, each proof carries part of its witness, $sw$, encrypted under a key $ke$ that only the prover holds. To allow long signature keys, $sw$ holds only their digest $kd$, and clause (b) pays for this with a second rewinding, the term $`p'_h`$. A chain may choose at genesis to put the signature key $vk$, the reserved upgrade word $uw$ and the key $k$ that hides the signature there instead. This *short* $sw$ costs 64 bytes of upload, or 80 with our signer. It excludes long signature keys, and whoever finds $ke$ now learns $vk$ too.

In return $`p'_h=0`$, so clause (b) is the bound of clause (a) plus $\varepsilon_u$. For (a) itself, the reduction's test of a candidate $ke$ still omits the signature check and clause 5 of the relation, as in Section S15 of the page on set W. It now computes $kd$ from $vk$ and $uw$. The constraints of $h^{\mathsf{vk}}$ and $h^{\mathsf{kd}}$ therefore join those that (a) takes to be correct.

## 7. Other results that carry over to set A

These notes analyze several options on other formats of the flat design. Three of them can be had on set A. The lemma is a sketch, apart from Sup, Dbl, Dev and Thf in part (a). There the attacker already plays all hosts, so Theorem 1 gives the bound.

**Lemma 8 (options on set A; a sketch).** With ideal oracles, the following hold on set A.

(a) *Light wallets.* Corollary S9 of [the supplement to the ledger's theorems](flat-ledger-theorems-details.md) lets a wallet fetch only headers and some columns of each block, under its assumption (V) that every header the wallet takes belongs to a valid, published block. It holds classically, with $T/W'$ added to the bound, if the columns' hashes have 255 bits and the wallet treats the tops that it is served as F3 says: at each proof it rehashes the chain behind $nr$ from them, and refuses unless the result matches the anchor's header. It caches reads by the epoch and that epoch's entry in the chain, in place of the root $R_f$.

(b) *Adding the encrypted witness later.* Theorem S10.1 of [the supplement on options](../quantum-proofs/quantum-ledger-reductions-options.md) covers a chain that starts under *lower* rules, with no encrypted witness, and adds it at a height fixed at genesis. The attacker must be classical until that upgrade is final. The theorem holds for lower rules F1 to F9 at A's widths without clause 6, with $R=(2^{16}+1)2^{-b_1}Q_0/\delta_R$, if lower anchors are checked against the $nr$ of lower headers. Its hypotheses stay: the trusted string (Ξ), the finality condition Fin, unchanged timing and validators that do not prune. Either the string has 24 bytes, and its term becomes $Q_02^{-192}$, or the calls that hold it are long ones. Lemma 5 has no counterpart here, so taking F9's chained oracles as ideal is a heuristic.

(c) *Pins.* Theorem A1 and Corollary Q′ of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) do without the encrypted witness, by sending statistically binding commitments, called pins there. They hold with the random-modulus proof, given a layout of the witness bits that the reduction reads. As there, $pid$ names the pins, Tie has the constraints of Section S7 of [the supplement on the clock](../quantum-proofs/quantum-ledger-reductions-segments.md), and the pins fail to bind with probability at most $2^{-63}$.

*Proof sketch.* (a) The wallet's moves now read the tops as well as the headers and the columns. A false column gives a collision on the truncated hash in time $T$. A false table of tops gives a clash of $G$-digests, which Theorem 1 already pays for, since the wallet's queries count in $Q$. (b) The epoch trees from before the start of the two hash chains, and so their tops, are complete below height $t_1$ and lie in the drawn key. Both chains start there, under the string. Lower witnesses come from Theorem 2 of [the ledger theorem](ledger-theorem-no-oracle.md), and Lemma 17 of the quantum reductions descends from true tops in place of roots. (c) (SY°) allows any set $\mathcal{I}$ of polynomials to be read at the entry $`I^{*}`$, and Lemmas 13 and 14 of the quantum reductions descend from tops, as Lemma 16 does in the main page's Theorem 2. ∎

Other compositions are open.

- The short oracle calls of Section S12 of the supplement on options need a rule on tags that F9 does not meet.
- [The clock](../quantum-proofs/quantum-ledger-reductions-segments.md) of Section S1, and its use in Theorem S4.7 of the supplement on options, are stated for wallet proofs without the random-modulus test.
- So are extraction by tags (Section S5 of the supplement on options) and a device that proves (Section S11 there, and Section S5 of the supplement to the ledger's theorems). For the last, Theorem S9.2 of [the supplement on our AES signature](../signing/aes-proof-signature-flat-design.md) sketches classical safety on set A, with the logged design's approval proof.
- Part (b) is stated for A's widths and unkeyed trees. Lower rules with short digests, which rest on multi-collisions, or with keyed trees lie outside it.
