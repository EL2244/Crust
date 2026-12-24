# One re-encryption for many keys: trial decapsulation under ML-KEM

A [scanning wallet](../../09-delivery.md) finds its payments by trying to decrypt every payment on the chain. If it has $M$ ML-KEM keys, it must try each ciphertext under each key, and in constant time, lest it reveal which payments are its own. Does that take $M$ full decapsulations?

It takes $M$ decryptions, but only one re-encryption. The wallet decrypts under every key, lets redundancy in the payment point to the right one, and runs the costly Fujisaki–Okamoto check for that key alone. It never accepts a payment that standard decapsulation would not. In our format, a classical attacker with $2^{64}$ random-oracle queries makes it overlook a valid payment with probability at most about $2^{-60}$, even when the attacker chooses the keys, so long as they are distinct. Against quantum queries the bound reaches 1 at $2^{60.7}$, short of the $2^{64}$ that we usually aim at.

With eight ML-KEM-1024 keys and batches of 16, our code takes 6.7 µs per ciphertext on a server core. Eight standard decapsulations take 33 µs in the fastest library that we timed, with precomputed keys, and 213 µs in AWS-LC. Within our code, re-encrypting once instead of eight times gives a factor of 3.2. The method departs from FIPS 203's interface: everyone who reads the account must reject invalid ciphertexts explicitly.

## 1. The idea

An address here contains an ML-KEM public key, so anyone can link two addresses that share one. That is why an account has several keys. A payment to an address posts a *record* $(c,w)$, where $c$ is an ML-KEM ciphertext and $w$ holds the payment's details, hidden under pads derived from the shared key.

Decapsulation first decrypts $c$ to a message, and hashes the message to get a shared key. It then encrypts the message again and checks that the result is $c$. If the check fails, it returns a pseudorandom *rejection key* instead. Most of its time goes into the re-encryption and the rejection key. Yet, barring collisions, a ciphertext passes the check under at most one key. If we knew which key that could be, we could skip the rest.

The record can tell us. In our format the first 256-bit word of $w$ hides a header, 124 of whose bits are known in advance. Call these bits the *tag*. Suppose that a wallet has eight keys, and a record pays key 5. The wallet decrypts under all eight, gets eight candidate shared keys, and removes the first word's pad with each. Seven give noise, and key 5 shows the tag. The wallet then re-encrypts under key 5 only.

Most records are for someone else, and show the tag under no key. For these the wallet re-encrypts anyway, under key 0. It makes its choice with bit masks instead of branches, so every record costs the same work.

What if a wrong key shows the tag too, and is chosen in place of the right one? An attacker who knows the keys can pick $w$ to suit any one of them. To suit two, it needs two pads that agree in 124 bits. That sounds like a birthday search, of about $2^{62}$ steps. But a payment is lost only if one of the two is the key under which $c$ re-encrypts, and $c$ already fixes that key's pad. So the attacker has to hit a target, and each try succeeds with probability at most $2^{-124}$.

## 2. Readers and the tag selector

Key $`i<M`$ has a public part $ek_i$, a decryption secret $s_i$ and a rejection secret $z_i$. The $ek_i$ are all distinct. The KEM's hashes are $G$, $H$ and $J$, and the application's are $F$ and $H'$. The hash $G$ returns two 256-bit words, and the others return one. From a ciphertext $c$, key $i$ gets a message, a candidate shared key and encryption randomness:

```math
m_i=\mathsf{Dec}(s_i,c),\qquad (K_i,\omega_i)=G(m_i,H(ek_i)).
```

Key $i$ is *valid* for $c$ if $\mathsf{Enc}(ek_i,m_i;\omega_i)=c$. Standard decapsulation returns $K_i$ if $i$ is valid, and $J(z_i,c)$ if not.

The application fixes a function $`\mathsf{Open}_i(K,c,w)`$, which returns an output, such as a payment to credit, or $\bot$. We ask only that it return $\bot$ unless the first word $w_0$ passes the *tag test*

```math
w_0\oplus F(K,H(ek_i),H'(c))\in V,
```

where the set $V$ may vary from record to record but is the same for all keys, and always lies in a fixed affine subspace of codimension $\beta$. So $\beta$ is the length of the tag.

A *reader* returns a set of outputs for each record. We compare three.

- The *implicit reader* IR runs $`\mathsf{Open}_i`$ for every $i$, on the key that standard decapsulation returns.
- The *explicit reader* ER does so for valid $i$ only.
- The *selecting reader* SR computes one index $\sigma$ by some rule, its *selector*. If $\sigma$ is valid, it returns $`\mathsf{Open}_{\sigma}(K_{\sigma},c,w)`$.

A *miss* is a valid $i\ne\sigma$ with $`\mathsf{Open}_i(K_i,c,w)\ne\bot`$. The adversary submits $L$ records adaptively and sees the outputs. Let $Q$ count all oracle queries, including those of key generation, of SR and of ER. Decryption failures, which [Barbosa et al.](https://eprint.iacr.org/2025/1562) study, cost all three readers alike and do not enter the comparison.

**Theorem 1 (one re-encryption is enough).**

(a) For every selector, $\mathrm{SR}\subseteq\mathrm{ER}\subseteq\mathrm{IR}$, and $\mathrm{SR}=\mathrm{ER}$ unless there is a miss.

(b) Let the $z_i$ be uniform, hidden, and independent of the $s_i$ and of $\mathsf{Open}$'s secrets, which the adversary may hold. Let $\epsilon_J$ be the $M$-key PRF advantage against $J$, and $\epsilon_F$ the one-query PRF advantage against $F$ keyed by $K$. Then $\mathrm{IR}\ne\mathrm{ER}$ on some record with probability at most $\epsilon_J+LM(\epsilon_F+2^{-\beta})$.

(c) Let the selector be a *tag selector*: it runs the tag test under $\sigma$, and whenever some key $i$ passes on $K_i$, so does $\sigma$ on $`K_\sigma`$. Let $F,G,H,H'$ be random oracles, queried classically. For all keys and messages, let fresh encryption randomness give any one ciphertext with probability at most $2^{-\gamma}$. Then, even if the adversary chooses all the keys,

```math
\Pr[\text{miss}]\le Q2^{-\beta}+Q^2(2^{-\gamma}+2^{-254}).
```

*Proof.* (a) For a valid key, standard decapsulation returns $K_i$. The rest follows from the definitions.

(b) Run the adversary against ER, which never reads the $z_i$. This run agrees with the run against IR until the readers first differ. Replace the $J(z_i,\cdot)$ by random functions, at a cost of $\epsilon_J$. Now fix a record and an invalid key. Its rejection key is uniform and independent of the run, even if $c$ repeats, so it passes the tag test with probability at most $2^{-\beta}+\epsilon_F$. Sum over records and keys.

(c) Say that a query $(m,H(ek))$ to $G$ *defines* the ciphertext $\mathsf{Enc}(ek,m;\omega)$, where $\omega$ comes from its answer. The $Q^2$ term pays for two kinds of accident. One is that $H$ or $H'$ has a collision, or returns a value that an earlier query already held. The other is that a query defines a ciphertext that was already defined, or already hashed by $H'$.

Without these, a ciphertext that is valid for some key was defined by exactly one query, made before the ciphertext was hashed. So $H'(c)$ fixes the input of $F$ for the valid key, and other keys have other inputs. Each query to $F$ thus has at most one *partner*: the valid key's input for the same ciphertext.

In a miss, the valid key $i$ passes the tag test, and therefore so does $\sigma\ne i$. Adding the two tests cancels $w_0$, and puts the sum of the two values of $F$ in a fixed subspace of codimension $\beta$. The later of the two values is uniform, so a query and its partner do this with probability $2^{-\beta}$. There are at most $Q$ such pairs. ∎

The proof of (c) counts events among the oracles' answers, and never asks whose keys they are or when they were chosen. So its bound, and that of (d) below, also holds if the keys change from record to record, and for a miss at any of many wallets. For this, $Q$ must count the queries of them all, the keys tried on one record must be distinct, and all the wallets' affine subspaces must be parallel.

### Quantum queries

A miss is a search for a target, so a quantum attacker gains the square root that Grover's algorithm gives. Up to constants and a term for collisions, that is all it gains.

**Theorem 1(d) (quantum queries).** In the setting of Theorem 1(c), let the adversary query the oracles in superposition. Put $p=2^{-256}$ and $\epsilon=\max(2^{-\gamma},p)$. Then

```math
\Pr[\text{miss}]\le\Big(Q\sqrt{6\cdot2^{-\beta}}+\sqrt{11\,Q^3\epsilon}\Big)^2+10p.
```

*Proof.* We use the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), in the model and notation of K4 in [our lemmas on quantum oracles](../quantum-proofs/quantum-oracle-kit.md). Each input has a cell, which is empty or holds a value, and after $s$ queries at most $s$ cells are not empty. A query acts on its cell as $U=SOS$, where $O$ is diagonal and $S$ passes between the compressed and the standard basis.

A direct count fails at one point. The valid key's input to $F$ may be queried after many others with the same $H'(c)$, and its one value then meets many targets. So we read that cell in the standard basis, where queries leave it alone, and all other cells in the compressed one.

Let $D$ be the database of $G$, $H$ and $H'$. Entries $H(ek)=h$ and $G(m,h)=(K,\omega)$ *define* $c=\mathsf{Enc}(ek,m;\omega)$, and with an entry $H'(c)=y$ they *link* the input $x=(K,h,y)$ of $F$. Let $\mathsf{Col}$ say that $H$ or $H'$ has a collision in $D$, or that a ciphertext is defined twice. The *row* $y$ is the set of cells $(\cdot,\cdot,y)$ of $F$, and outside $\mathsf{Col}$ it has at most one linked cell. For a row with a linked cell $x$, let $E_y$ project onto the states in which $x$ is $S\lvert a\rangle$, and another cell of the row holds a value in $a+V_0$, for some $a$. Here $V_0$ is the linear subspace parallel to the affine one that contains $V$. For other rows $E_y=0$. The projector $\mathsf{Bad}$ acts, for each $D$, as 1 if $\mathsf{Col}$ holds, and otherwise as the union $B_D$ of the $E_y$, which act on different rows. It starts at zero and reads only the oracles. So the proof of K4b applies, and $`\lVert\mathsf{Bad}\,\psi\rVert`$ grows by at most $`e_s=\lVert\mathsf{Bad}\,U(1-\mathsf{Bad})\psi\rVert`$ at the $`s`$-th query. We fix the query's input and character, and may take $D$ without the queried cell to be outside $\mathsf{Col}$.

*A query to $F$.* At a linked cell, $U$ is diagonal in the basis that $E_y$ reads, so it commutes with $\mathsf{Bad}$. In a row with no link, $\mathsf{Bad}$ does not read the cell. Otherwise fix all other cells, each in its basis. On the queried cell, $\mathsf{Bad}$ is 1 or the set $a+V_0$, of density $2^{-\beta}$. By K4a, $e_s\le\sqrt{6\cdot2^{-\beta}}$.

*A query to $G$, $H$ or $H'$.* An empty row is orthogonal to its $E_y$, so the set $R$ of rows that are not empty commutes with $\mathsf{Bad}$ and with $U$. Fix $R$ and the other entries of $D$, fewer than $s$ in all. Let $L$ be the set of values of the queried cell for which $\mathsf{Bad}$ acts on these states otherwise than for an empty cell.

- For $H'(c)$, a value outside $R$ that no other entry of $H'$ holds makes no collision, and links a cell only in an empty row.
- For $H(ek)$, a value that no other entry of $H$ holds, and no input of $G$ in $D$ names, changes nothing.
- For $G(m,h)$, at most one entry of $H$ holds $h$. A value changes nothing unless the ciphertext that it defines is already defined, or has an entry in $H'$.

So $L$ has density at most $\lambda=(s-1)\epsilon$. The part $(1-L)U(1-L)$ and the diagonal of $LUL$ move nothing into $\mathsf{Bad}$. By K4a the rest has norm at most $\sqrt{6\lambda}+6\lambda$, so $e_s\le2\sqrt{6\lambda}$, which holds trivially when $6\lambda>1$. The sum of $\sqrt{s-1}$ over $s\le Q$ is at most $\frac23Q^{3/2}$, and $`(4/3)^2\cdot6<11`$.

*The end of the run.* In a miss, the readers have made classical calls for $H(ek_i)$, $`H(ek_\sigma)`$, $G(m_i,H(ek_i))$, $H'(c)$ and the two values of $F$. Each of these cells is then exactly $S$ applied to its value. By K4e, all but the valid key's cell of $F$ show their values in the database, except with probability $10p$. If they do, either $\mathsf{Col}$ holds, or the valid key's cell is linked, the other cell differs from it in $h$, and their values differ by an element of $V_0$. Either way the state lies in $\mathsf{Bad}$. ∎

### ML-KEM's ciphertexts are well spread

The hypothesis on $\gamma$ is the usual *spreadness* condition of Fujisaki–Okamoto proofs. ML-KEM expands its 256 bits of encryption randomness with a PRF, and its matrix from a 256-bit seed. If these expansions are random functions, then outside an event of probability $2^{-348}$ the hypothesis holds with $\gamma=255$, for all keys and messages at once. For ML-KEM-1024 only the PRF need be random.

*Proof.* We use FIPS 203's notation. The ciphertext compresses $(u,v)$, where $u=A^{\top}y+e_1$ modulo $q=3329$, and $y$ and $e_1$ are short vectors drawn from the PRF. So $u$ depends only on the matrix seed and on $\omega$, and it suffices to show that under any one seed no three values of $\omega$ give the same compressed $u$.

For ML-KEM-1024 the error $e_1$ is enough. Compression to 11 bits merges at most two consecutive residues, and the two likeliest values of an error coefficient have probabilities $3/8$ and $1/4$. So a fresh $\omega$ gives any one compressed $u$ with probability at most $`(3/8+1/4)^{1024}<2^{-694}`$. There are $2^{256}$ seeds and fewer than $2^{766}$ triples, and a triple agrees with probability below $2^{-1388}$, for $2^{-366}$ in all.

The two smaller sets, with $(k,\eta_1)=(2,3)$ and $(3,2)$, compress to 10 bits and merge up to four consecutive residues. That can hide most of $e_1$, so we show instead that the ciphertext determines $y$. Suppose that $y\ne y'$ give the same compressed $u$. Then $f=y-y'$ has coefficients at most $2\eta_1$ in absolute value, and $A^{\top}f$ at most $3+4$. We bound the share of matrices that have such an $f$ by a counting argument of the kind in Lemma 3.2 of [Stehlé and Steinfeld](https://eprint.iacr.org/2013/004).

Modulo $q$ the ring splits into 128 fields of size $q^2$. Let the $k$ components of $f$ vanish together in exactly $j$ of them. A nonzero component has field norm at least $q^{2j}$ and, being short, at most $(32\eta_1)^{256}$. So $j\le 72$ when $\eta_1=3$, and $j\le 65$ when $\eta_1=2$.

The ring elements that vanish in those $j$ fields form an ideal, and correspond one to one to their top $256-2j$ coefficients. The components of $f$ lie in this ideal, and for uniform $A$ those of $A^{\top}f$ are independent and uniform in it. Each top coefficient of $f$ has $4\eta_1+1$ possible values, and each of $A^{\top}f$ is small enough with probability $15/q$. Summing over $f$ and over the sets of fields, such an $f$ exists with probability at most

```math
2^{128}\left(\frac{15(4\eta_1+1)}{q}\right)^{k(256-2j)},
```

taken at the largest $j$. This is below $2^{-788}$ for both sets, and a sum over the $2^{256}$ matrix seeds gives $2^{-532}$. Outside that event a ciphertext determines $y$. Any one $y$ has probability at most $`(5/16)^{512}<2^{-859}`$ in ML-KEM-512, and $`(3/8)^{768}<2^{-1086}`$ in ML-KEM-768. So among the fewer than $2^{511}$ pairs of values of $\omega$, two give the same $y$ with probability below $2^{-348}$. ∎

### The bound in our format

Our records follow the eight-key memo, the default payment format in [the specification of the recursive design](../systems/recursive-design-specification.md), a ledger built on hash-based proofs that anyone can merge. There $w_0$ hides 120 bits that name the address, a fixed byte, and a 128-bit position in the transaction's public list of actions (its spends and outputs). The list has fewer than $2^{12}$ actions, and the code refuses a longer one. So $\beta=116+8=124$, and $V$ holds the words with that byte and a position inside the list.

In this format $F$ takes its own hash of $ek_i$, and hashes twice: $F=F_2\circ F_1$, where $F_2$ maps 256 bits to 256. For the first difference, treat the two hashes of $ek$ as one oracle with a 512-bit value, and count a collision in either half. For the second, fix $F_2$. Each of the $2^{124}$ cosets of the subspace has $2^{132}$ preimages on average, and by a Chernoff bound none has more than $1+2^{-50}$ times that, except with negligible probability. So $F_1$ takes the place of $F$ in both proofs, with targets of density $(1+2^{-50})2^{-\beta}$.

The classical collision terms together stay below $Q^22^{-253}$, and at $Q=2^{64}$ a miss has probability at most about $2^{-60}$. The quantum bound holds with $\epsilon=2^{-255}$. Its first term reaches 1 at $2^{60.7}$ queries, and its second at $2^{83.8}$. At $2^{50}$ queries the bound is $2^{-21.4}$. Both bounds also gain the $2^{-366}$ of the spreadness argument. [A script](../../code/delivery/trial-decapsulation/terms.py) computes these figures and those below.

These figures fall short of the aims of [profile P1](../../conventions.md#profiles-p1-and-p2), about $2^{128}$ classical and $2^{64}$ quantum queries. The classical bound reaches 1/2 at $2^{123}$ queries, and the quantum one says nothing at $2^{64}$. It would take a tag of 131 bits to bring it below 1 there, which in this format means lists of at most 32 actions. Both bounds give the attacker every key, and we have no better one for an attacker who holds none. They also take each hash as one oracle on whole inputs, while our $F_1$, $F_2$ and $H'$ are BLAKE3 hashes of two or more blocks. For quantum queries, [that step is open](../systems/hash-modes.md#quantum-attackers).

In Theorem 1(b), the advantages are taken at the size of the whole run, with up to $LM$ queries to the $J(z_i,\cdot)$. With ideal hashes, neither $\epsilon_J$ nor $\epsilon_F$ is needed. The run against ER is independent of the $z_i$ even when all the oracles are fixed. By Chernoff bounds as above, for every $c$, key and coset at once, the map $z\mapsto F(J(z,c),H(ek_i),H'(c))$ sends at most a share $(1+2^{-49})2^{-124}$ of all $z$ into the coset, except with negligible probability. So the bound is $LM(1+2^{-49})2^{-124}$, for classical and quantum queries alike.

Now let the $z_i$ derive from $N$ secret uniform 256-bit keys that appear only in oracle inputs. The bound gains $N^22^{-257}$, for two equal keys. Classical queries then add $QN2^{-256}$, and for quantum queries K3a of [our lemmas](../quantum-proofs/quantum-oracle-kit.md) adds $2Q\sqrt{N}2^{-128}$ to its square root. Each layer of derivation above these keys adds the same terms again. For eight accounts of eight keys, $Q=2^{64}$ and a year of full blocks (Section 5), the bound is about $2^{-89}$ in both cases.

### Why every reader must reject explicitly

By Theorem 1(b), an outsider cannot tell IR from ER. In our format one secret key derives the $s_i$, the $z_i$ and $\mathsf{Open}$'s secrets, so (b) covers only those who lack that key, and gains a PRF term for all the accounts' keys at once. The $z_i$ come from the incoming viewing key, so a viewer is not covered either.

A holder of $z_i$, such as a co-owner of the account, can tell the readers apart. It takes an invalid $c$ and writes a payment under the rejection key $J(z_i,c)$. A wallet that runs IR credits the payment, and one that later rescans with SR does not find it. So ER must be the rule for all readers of an account.

This is where we leave FIPS 203, whose decapsulation may not return the result of its check. With a standard library, ER can be had by testing $K\ne J(z_i,c)$ on the returned key, which for ideal $G$ and $J$ errs with probability at most $Q2^{-256}$. This needs care, since a wrongly computed $J$ makes the test accept invalid ciphertexts.

### What the keys must satisfy

Theorem 1(c) and (d) need $G$ to read the true $H(ek_i)$. FIPS 203's expanded decapsulation key stores this value, and [Schmieg](https://eprint.iacr.org/2024/523) shows that keys with a wrong one break ML-KEM's binding properties. Two chosen keys with one $s_i$ and one stored value would get the same $K_i$, and the same pad if $F$ read that value too. A reader that imports expanded keys must therefore run the standard's hash check.

Distinct keys matter as well, since two copies of a key would both pass. Accounts that share a key therefore share one trial, and are told apart inside $\mathsf{Open}$. Our code derives keys from seeds, and tests only that the accounts' roots are distinct. Equal $ek_i$ then need a collision in one of the three 256-bit hashes that lead from a root to the matrix seed. Counting these among the collisions leaves the classical terms below $Q^22^{-253}$. It adds at most $12p$ to the quantum bound, where K4e reads out up to six more cells.

## 3. The algorithm

[Our code](../../code/delivery/trial-decapsulation) implements SR for ML-KEM-1024. It takes records in batches, 16 with AVX2 or 8 with ARM's NEON, and gives each record one lane of a vector. The number-theoretic transforms then never move data between lanes. Below, hats mark transformed values, and $(\hat{A},\hat{t})$ is an expanded public key.

1. Hash and decompress $c$, and transform $u$, once for all keys.
2. For each key, broadcast $`\hat{s}_i`$ to all lanes, decrypt, and compute $G$ and $F$. Update $(\sigma,m,\omega,K)$ by masks, keeping the first key that passes the tag test, or key 0 if none does.
3. Expand $\omega$ and re-encrypt under key $\sigma$.
4. Compare every coefficient with $c$. Run $\mathsf{Open}$ on $K$ whatever the result, reading the whole list so as to hide the position. Zero the outputs by a mask unless every check passed.

Step 3 is the delicate one, since each lane needs a different public key and which one is secret. We store the same coefficients of $\hat{A}$ or $\hat{t}$ for eight keys side by side, so that a shuffle indexed by $\sigma\bmod 8$ hands each lane its own. With more keys, all $M/8$ such groups are read and combined by masks.

Each further key costs one inner product, one inverse transform, one Keccak call and three BLAKE3 compressions. Standard decapsulation, even with cached matrices, spends another 13 transforms and 21 Keccak calls per key: 9 to expand $\omega$ and 12 for $J$.

On ARM, assembly code also runs Keccak in the integer pipelines while the vector unit computes BLAKE3. With eight keys, [12.5 of a record's 17 Keccak calls](../../code/delivery/trial-decapsulation/test.out) overlap in this way. The kernels follow the NEON transforms of [Becker et al.](https://eprint.iacr.org/2021/986) and the mixed scalar and vector Keccak of [Becker and Kannwischer](https://eprint.iacr.org/2022/1243).

## 4. Leakage

SR acts on decrypted messages before it has checked them, and a malicious ciphertext can steer $\sigma$. What does an observer learn from that? Let the adversary's *view* hold the memory addresses of the reader's code and data accesses, its cycle count, and everything that the calling wallet does: credits, fetches and replies. The *public shape* of a run is $M$, the lengths and counts, which records share a list, and where they lie. We make four assumptions.

- *Function.* The code computes SR, on records that were fetched whole beforehand.
- *Addresses.* The memory addresses are a function of the public shape, also while $\mathsf{Open}$ runs on the unchecked key.
- *Time.* The cycle count depends on those addresses, and not on operand values.
- *Caller.* Of the reader's values, only the masked outputs reach the caller.

**Theorem 2 (only the outputs leak).** Consider an ideal view, in which the same caller is fed ER's outputs while the code runs on dummy keys and records of the same public shape. Under the four assumptions, and for every selector, the real view is within statistical distance $\Pr[\text{miss}]$ of the ideal one. IR's outputs serve in place of ER's if $\Pr[\mathrm{IR}\ne\mathrm{ER}]$ is added.

*Proof.* The dummy run has the same addresses, and hence the same cycle count. The caller's inputs agree until SR and ER differ on a record, which is a miss by Theorem 1(a). ∎

Theorem 1(c) and (d) already give the adversary all the keys, so the view does not raise their bounds, provided that $Q$ counts the caller's queries. Theorem 1(b) bounds the added term only if the caller shows nothing of the $z_i$.

The point is that the selector only chooses, and never rejects. For a record that does not open, neither $\sigma$ nor the result of the check reaches the outputs or the memory addresses, so not even the KEM's rejection bit is revealed.

### Two tempting shortcuts (a sketch)

Since most records pass no tag test, why not re-encrypt only for those that do? An attacker could then submit a malformed $c$, guess the message that it decrypts to, and set $w_0$ to match. Whether the wallet re-encrypts would confirm the guess, which is just what the Fujisaki–Okamoto check exists to prevent. More generally, rationing re-encryptions by a test that reads $m_i$ or $s_i$ makes memory addresses or outputs depend on how invalid ciphertexts decrypt.

Nor should the wallet skip $\mathsf{Open}$ when the check fails. An attacker could copy $c$ from someone's payment, and only the payee would do the extra work. [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) show how timing can identify a payee remotely.

### How far the code meets the assumptions

We test the first two assumptions and sample the third, but do not prove that the code runs in constant time.

*Function* rules out faulty comparisons with $c$, such as those attacked by [Bhasin et al.](https://eprint.iacr.org/2021/104) and [Das](https://eprint.iacr.org/2026/1682). We [compare the code with a plain IR](../../code/delivery/trial-decapsulation/test.sh) on 23 kinds of honest and malicious record. The two agree on every kind but the payment under the rejection key, as they should.

*Addresses* rules out a comparison that stops early, whose timing [Guo, Johansson and Nilsson](https://eprint.iacr.org/2020/743) turn into key recovery. In [our tests](../../bench/ct/README.md), taint tracking on the machine code of eleven of the twelve builds (all but the one with Arm's SHA-3 instructions), with keys and records marked secret, finds, in five shapes, no branch or address that depends on them. It flags the six leaks that we plant.

*Time* is assumed for shuffles, blends, saturating arithmetic, minimum and maximum, multiplication and rotation. It is needed because the choice of key reads the $m_i$, as standard decapsulation does. The taint test also checks that no division reads a secret. Some processors have a mode that promises data-independent timing for listed instructions, which [Arranz-Olmos et al.](https://eprint.iacr.org/2025/759) study. Our NEON code sets it under Linux where it is offered. Our x86 code, which Section 5 times, does not set it.

[A timing test](../../bench/ct/README.md#timing) compares valid records with the 22 other kinds in batches of 16. No kind differed on eleven server processors and Apple's M2. On Ice Lake one run showed 7 cycles r.m.s. among the kinds, in a batch of 346,000 cycles; two repeats on fewer kinds did not. The test is coarse. It resolves between 0.004% and 0.1% of a batch's time and, on most of the servers, catches two of its three planted leaks.

*Caller* is the wallet's duty, and even the outputs need care. Storing a hit shows that a payment arrived, as it does with a standard reader. In our format the payer can open a record too, with its outgoing viewing key and no KEM. Our code returns this *payer's copy* as well, which is the same for all readers, and storing it shows that a payment was sent.

The view leaves out frequency scaling, speculation, faults, data prefetchers ([Guo, Nabokov and Johansson](https://eprint.iacr.org/2026/070)) and power ([Ueno et al.](https://eprint.iacr.org/2021/849)). It also leaves out key setup, where the time to expand the matrix depends on the public key, as [Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399) discuss.

## 5. What a scan costs

The tables give microseconds per record for ML-KEM-1024, on one core of an Intel Xeon 8375C (Ice Lake). They are medians from [one script](../../code/delivery/trial-decapsulation/timing.sh), whose [output](../../code/delivery/trial-decapsulation/timing.out) also has the ranges over nine runs.

[The baselines](../../code/delivery/trial-decapsulation/baseline) decapsulate key by key through the standard interface, with AWS-LC and with [the library of note 000003](../../../000003-fast-mlkem-mldsa/README.md), which can precompute the matrix and the rest of a key. These rows count decapsulation alone. The rows for our readers include all of the record's hashing, which for SR is 103 BLAKE3 compressions. Between the two groups stands ER in the batched code of SR: it re-encrypts under every key, and opens the record under the valid one.

The rows for SR and ER leave out key setup and, apart from the lone record, scan the same 256 records repeatedly. The records have 64 bytes of text, share one list and stay in the cache. Batches whose records have different lists are not timed. The code mixes lists in a batch only below 512 actions, so a longer list with few records leaves its batch partly empty.

| Eight keys | µs per record |
| --- | --: |
| Key by key, AWS-LC | 213 |
| Key by key, note 000003, AVX2 | 97 |
| with precomputed keys | 48 |
| with precomputed keys, and AVX-512 on 256-bit registers | 33 |
| ER in batches, AVX2 | 21 |
| **SR in batches, AVX2** | **6.7** |
| SR with SSE4 | 16 |
| SR in plain C | 61 |
| SR on a lone record, AVX2 | 99 |

SR is 5.0 times as fast as the best key-by-key row, and 7.2 times as fast as the best one that is also held to AVX2. Of the 7.2, a factor of 3.2 comes from re-encrypting once. The other 2.3 comes from batching, from unpacking $c$ once for all keys, and from computing no rejection keys. Vector code and full batches both matter. Plain C loses to the precomputed keys, and a lone record costs about as much as a batch of 16, so a wallet with only a record or two to try may do better key by key, with precomputed keys. It must still reject explicitly, which with a standard library adds one $J$ per key (Section 2).

The next table varies the number of keys, and the length of the public list, which elsewhere has 4 actions.

| SR | 8 keys | 32 keys | 128 keys | 256 keys | Eight accounts, 64 keys in all |
| --- | --: | --: | --: | --: | --: |
| List of 4 | 6.7 | 14 | 45 | 97 | 27 |
| List of 4,095 | 7.5 | 16 | 47 | 106 | 34 |

The first four columns are for one account, where each further key adds 0.3 to 0.4 µs. The recursive design's wallet scans eight accounts. These cost more than their keys alone would, because each account also tries to open the payer's copy, with its own hashing and two more passes over the list. The key tables take 15 kB per key. [The page on Arm](../systems/arm-wallet-runs.md) gives the times of this code on an Arm server core.

### What more keys buy

Each address uses a key drawn pseudorandomly from the account's $M$. Two addresses then share a key, and can be linked, with probability $1/M$, which is far from negligible. Someone who keeps requesting addresses collects all the keys after $M(1+1/2+\dots+1/M)$ requests on average, which is about 22 at $M=8$. A wallet that remembers which keys it has issued could redraw until it finds a new one, but a restore forgets those that were never paid.

Every reader pays for a larger $M$. Suppose that every block is full, with junk or otherwise, at 2 MB every 75 seconds. At 1.8 kB per record, that is up to 1.3 million records per day. The server core [scans them](../../code/delivery/trial-decapsulation/terms.py) in 8.5 seconds at $M=8$, or 9.6 with the longest lists. At $M=256$ it needs 124 seconds, where decapsulating key by key, measured at 1,123 µs per record, would need 24 minutes at best.

## 6. Lean and related work

[The Lean proofs](../../lean/shared/recursive-ledger) cover part of Theorem 1, for our format with all its checks on. For any selector, SR's outputs are among ER's (`fast_sub`), and one is lost only in a miss (`fast_miss`). For a tag selector, a loss means that on some record a valid key and another key both pass the tag test (`scanF_eq`). Their pads then agree in 124 bits ([`PS.twin_masks`](../../lean/delivery/one-key-kem-wallets/)), which is the event that the proofs of Theorem 1(c) and (d) bound. The KEM is abstract, with one hypothesis: on a valid ciphertext, the unchecked key is the one that standard decapsulation returns. The inclusion $\mathrm{ER}\subseteq\mathrm{IR}$, the probabilities, Theorem 2 and the code are outside Lean.

Trial decryption of every record is how wallets find payments in Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and in Sapling and Orchard. Tags are a known way to speed up such trials. The anonymous hints of [Libert, Paterson and Quaglia](https://eprint.iacr.org/2011/476) tell each receiver of a broadcast which component of the ciphertext to decrypt. [Mikić, Srbakoski and Praška](https://eprint.iacr.org/2025/112) use view tags, as Monero does, in post-quantum stealth addresses, and [Brézot, de Perthuis and Pointcheval](https://eprint.iacr.org/2023/836) use a tag to abort decryption early. Our tag chooses a key instead, and nothing stops early.

Theorem 1(b) is close to Theorem 4 of [Bindel et al.](https://eprint.iacr.org/2019/590), which passes from implicit to explicit rejection by way of key confirmation. [Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2022/365) and [Hövelmanns and Kudinov](https://eprint.iacr.org/2025/062) analyze the security of explicit rejection. That a ciphertext is hard to make valid for two users is the robustness of [Abdalla, Bellare and Neven](https://eprint.iacr.org/2008/440), which [Farshim, Libert, Paterson and Quaglia](https://eprint.iacr.org/2012/673) strengthen. [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) study it for post-quantum KEMs, together with collision-freeness across honestly generated keys, and [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2024/510) study ciphertexts that decrypt alike under several keys. Theorem 1(c) does not need to rule those out, since $G$ and $F$ both take $H(ek_i)$, so equal messages under different keys still give independent pads.

Another line of work does without re-encryption altogether, where we keep one: see [D'Anvers, Orsini and Vercauteren](https://eprint.iacr.org/2021/080), [Hoffmann et al.](https://eprint.iacr.org/2022/873) and [Hövelmanns, Hülsing, Majenz and Sisinni](https://eprint.iacr.org/2025/299).
