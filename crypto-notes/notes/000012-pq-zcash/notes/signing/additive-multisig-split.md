# Additive multi-signatures that absorb overlaps can be split

A multi-signature compresses many signatures on one message into a short *aggregate*. With BLS signatures the aggregate is simply their sum. But when two aggregates share a signer, their sum counts that signer twice, and the verifier has to be told so. [Hofheinz, Reichle and Wagner](https://eprint.iacr.org/2026/723) define *hint-free* multi-signatures, whose aggregates can be merged however they overlap, and verified from the set of signers alone. They build one from BLS, with an obfuscated program that subtracts the duplicates.

Could lattices do this, and keep the aggregate a sum? We show that any such scheme must let its signatures be taken apart again: if each summand gives its signer's signature, then about $\log_2 N$ well-chosen aggregates give back all $N$ signatures.

We then go the other way, and build from Module-LWE a sum that anyone can split into its summands. It yields hint-free signatures with no proof system, random oracle or key registration, for trusted random parameters and keys that sign a bounded number of messages. An aggregate of 1,024 signatures takes 6.0 kB, against 3.4 MB for a list of ML-DSA-65 signatures, but a one-time public key takes 138 MB.

## 1. The two ideas

**Merge and subtract.** Suppose that a merge always gives the sum over the union, with each signer counted once. Take six signers, and name them by the pairs 12, 13, 14, 23, 24 and 34. Make four aggregates: the first for the signers whose name contains a 1, the second for those whose name contains a 2, and so on. Merging all four gives the sum of all six signatures. Merging only the third and fourth gives the sum for everyone but signer 12, since every other name contains a 3 or a 4. The difference is the signature of 12, and the other five come out in the same way.

So four aggregates hold six signatures. With longer names, 13 aggregates hold 1,024 signatures, and 23 hold a million. We call this *splitting*. For very many signers it works only if each signature carries little information beyond the public keys, and Section 3 draws this and other consequences.

**Split and add again.** If a sum can be split, overlaps are easy: split both inputs, discard the duplicates and add up what is left. To make such a sum, let two signers hold short secret vectors $k$ and $k'$, which will serve as their signatures. Each publishes LWE samples under a common square matrix $B$, shifted by its own small multiplier:

```math
c=(B+gzI)k+e,\qquad c'=(B+gz'I)k'+e'.
```

Here $z\ne z'$, and $g$ is an integer well above the noise and well below the modulus. A shifted uniform matrix is still uniform, so the samples hide the secrets. But whoever learns the sum $K=k+k'$ can compute

```math
c+c'-BK=g(zk+z'k')+(e+e')
```

and round away the noise. They now know $k+k'$ and $zk+z'k'$, and can solve for both secrets. Section 4 extends this to $N$ signers.

## 2. The model

We follow Definitions 8 and 9 of Hofheinz, Reichle and Wagner. A signer makes a *single* signature $\mathsf{Sig}(sk,m)$. Two deterministic algorithms merge and verify: $`\mathsf{Agg}((S_j,\sigma_j)_j,m)`$ and $\mathsf{Ver}(S,m,\sigma)$, where $S$ and the $S_j$ are sets of public keys. A scheme is *correct* if honest signatures are accepted, and any accepted inputs merge to an output accepted for $\bigcup S_j$. It is *unforgeable* if an attacker with a signing oracle for $pk$ cannot find an accepted $`(S^{*},m^{*},\sigma^{*})`$ with $`pk\in S^{*}`$ and $`m^{*}`$ fresh. Our reductions cover quantum attackers who make classical queries, provided that the assumptions hold against them.

Setup takes the security parameter $\lambda$ and a bound $N$, and outputs parameters $par$. Every union has at most $N$ keys, from a universe of any size. Signatures and aggregates have $s$ bits, and public keys have $p$ bits. We write $S-i$ for $S$ without signer $i$.

The *honest experiment* $E$ generates $par$ and $N$ keys, chooses $m$ from $par$, and signs $\sigma_i\gets\mathsf{Sig}(sk_i,m)$. We write $\sigma_S$ for the aggregate of the single signatures in $S$. The public view $V$ consists of $par$, the public keys, $m$ and any random oracle. Given $V$, the $\sigma_i$ are independent. Two equal honest keys would allow a forgery, and every error $\varepsilon$ below includes that event.

A set and a message are *efficiently chosen* if they are computed efficiently from $par$, all the secret keys and all the signing randomness. An *honest history* of $S$ is the result of an efficiently chosen sequence of merges that starts from the $\sigma_i$ with $i\in S$. Each signer contributes one signature, which may be used many times.

**Splitting.** A scheme has splitting $(s',\varepsilon)$ if there are deterministic polynomial-time algorithms $\mathsf{Pack}$ and $\mathsf{Open}$ as follows. $\mathsf{Pack}$ maps $m$ and the keys and single signatures of $S$ to a *pack* $w$ of $s'$ bits. For efficiently chosen $S$ and $m$, except with probability $\varepsilon$, $\mathsf{Open}(S,m,w,i)=\sigma_i$ for all $i\in S$.

**Additivity.** Let an efficient map $x$ send each $(S,m,\sigma)$ to an abelian group, and let an honest $\sigma_i$ be efficiently computable from $pk_i$, $m$ and its *summand* $`x_i=x(\{pk_i\},m,\sigma_i)`$. The scheme is *additive* with error $\varepsilon$ if, for efficiently chosen $S$ and $m$ with $|S|\ge 2$, and honest histories $\sigma$ of $S$ and $\sigma^i$ of $S-i$, except with probability $\varepsilon$,

```math
x(\sigma)=x(\sigma^i)+x_i\quad\text{for all }i\in S.
```

**Binding linear check.** Additivity is often forced by the verifier. Take $x$ as above, again with $\sigma_i$ computable from $x_i$, and with values in a subset $D$ of the group. A scheme has a *linear check* if, for honest keys, acceptance implies

```math
h_m(x)=\sum_{pk\in S}u(pk,m),
```

where $u$ is public and $h_m$ is a homomorphism fixed by $par$ and $m$. The check is *binding* if it is hard, given $par$, to find $m$ and $x,x',x''\in D$ with $0\ne x-x'-x''\in\ker h_m$. An injective $h_m$ is binding, as with BLS. So is multiplication of short vectors by a random matrix, under SIS at three times the norm bound.

Here $h_m$ cannot depend on the keys, and the definition leaves out trapdoor, randomized and Fiat–Shamir schemes, and recursive proofs. Some schemes multiply each summand by a coefficient, its *weight*. They too are left out if the weights are derived from the whole set of keys, or hidden from the verifier. [A supplement](additive-multisig-split-bounds.md) treats hidden weights, and batch arguments whose merges give one canonical string.

## 3. What absorbing overlaps forces

### Splitting

For $N$ signers, take the least $\ell\ge 2$ with $\binom{\ell}{\lfloor\ell/2\rfloor}\ge N$, so that $\ell=\log_2N+\frac12\log_2\log_2N+O(1)$. Name the signers $i\in S$ by distinct sets $J_i\subseteq[\ell]$ of size $\lfloor\ell/2\rfloor$, and let $`S_l=\{i:l\in J_i\}`$. The pack is $`w=(\sigma_{S_l})_l`$, skipping empty sets, and has at most $s'=\ell s$ bits.

Let $A$ be the merge of all of $w$, and $A_i$ the merge of the entries with $l\notin J_i$. No name contains another, so $A$ and $A_i$ are honest histories of $S$ and $S-i$. Both are computed from $w$, and $A_i$ does not depend on $\sigma_i$.

**Theorem 1 (additive schemes split).**

- (a) A scheme that is additive with error $\varepsilon$ has splitting $(\ell s,\varepsilon)$.
- (b) A correct scheme with a binding linear check is additive, with an error $\varepsilon$ of at most the advantage against binding plus the probability of two equal honest keys. For $N\ge 2$ distinct keys, unless they break binding, any accepted single signature on $m$ that the signers find for $pk_i$ has the same summand $x_i$.
- (c) Conversely, unforgeable single signatures with splitting $(s',\varepsilon)$ give an unforgeable scheme of size $\max(s,s')$ that is correct on honest inputs: an honest history that forms $j$ packs is accepted except with probability $j\varepsilon$.

*Proof.* (a) If $|S|=1$, let $w=\sigma_i$. Otherwise $\mathsf{Open}$ computes $x_i=x(A)-x(A_i)$, and from it $\sigma_i$.

(b) Honest histories are accepted. If the keys are distinct, subtracting the checks shows that $x(\sigma)-x(\sigma^i)-x_i\in\ker h_m$, for the summand $x_i$ of any accepted single signature. The whole experiment runs from $par$ alone, so a nonzero value breaks binding.

(c) Accept a pack exactly when every signature opened from it is accepted, and merge by opening and packing again. A forged pack opens to a forged single signature for $pk$ on $`m^{*}`$. ∎

Part (a) needs only two rounds of honest merging. It opens the pack, and says nothing about opening one aggregate $\sigma_S$ alone. The scheme of (c) need not merge malicious inputs correctly. It is itself additive, with $x$ the vector of opened signatures and an error of $\varepsilon$ for each pack formed.

### Little room for entropy

A pack compresses $N$ signatures into $s'$ bits, so beyond the public keys they can hold little more than $s'$ bits of entropy between them. We state this for any distribution that merely looks like the honest one.

**Theorem 2 (entropy of signatures).** Let a scheme have splitting $(s',\varepsilon)$. Let $(V,\sigma_1,\ldots,\sigma_N)$ have any distribution in which the $\sigma_i$ are $s$-bit strings, independent given $V$, and which no efficient test distinguishes from $E$ with advantage above $\delta$. Then

```math
\sum_iH(\sigma_i\mid V)\le s'+1+(\varepsilon+\delta)Ns.
```

*Proof.* One can test efficiently whether $\mathsf{Open}$ errs, so here it errs with probability at most $\varepsilon+\delta$. By independence, $`\sum_iH(\sigma_i\mid V)\le s'+H((\sigma_i)_i\mid V,w)`$. Fano's inequality bounds the last term. ∎

For example, suppose that a *lossy* pair $(pk,\sigma)$, whose key leaves the signature undetermined, can be sampled from $par$ and $m$ alone, and looks like an honest pair up to advantage $\delta_1$. A hybrid over the signers gives $\delta=N\delta_1$, so the bound applies to the lossy signatures, even if an honest key determines its signature. This argument does not reach lossy pairs that must be planted through $par$ or an oracle.

With negligible errors, the bound leaves about $s'/N$ bits per signer, so it bites only at large $N$. For aggregates of 6.0 kB it [allows](../../code/signing/additive-multisig-split/sizes.out) about 600 bits at $N=2^{10}$, fewer than 128 from $N=2^{13}$, and less than one from $N=2^{21}$. If no key, honest or not, has more than one accepted signature on $m$ under any parameters, then $V$ fixes the signatures except with probability $\delta$, because acceptance is an efficient test, and both this bound and the next theorem are vacuous.

A similar bound holds without additivity, as long as an aggregate's value does not depend on its history. Then adding the last signer brings, on average, at most about $s'/N$ new bits. Let $h_2$ be the binary entropy.

**Theorem 3 (entropy of a history-independent aggregate).** Let $x(S,m,\sigma)$ be an efficient map that, in $E$, agrees on any two honest histories of $S=[N]$ except with probability $\varepsilon$. Take a distribution as in Theorem 2, with $\varepsilon'=\varepsilon+\delta\le 1/2$. Then, for $x_S=x(A)$ and $s'=\ell s$,

```math
\sum_iH(x_S\mid V,A_i)\le s'+N(h_2(\varepsilon')+\varepsilon's).
```

*Proof.* Independence gives $\sum_iI(\sigma_i;w\mid V)\le s'$. Since $w$ determines $x_S$ and $A_i$, and $A_i$ does not depend on $\sigma_i$,

```math
I(\sigma_i;w\mid V)\ge I(\sigma_i;x_S\mid V,A_i)=H(x_S\mid V,A_i)-H(x_S\mid V,A_i,\sigma_i).
```

The event $x_S\ne x(\mathsf{Agg}(A_i,\sigma_i))$ is efficiently testable, so it has probability at most $\varepsilon'$. Fano's inequality bounds the last term. ∎

This reaches weights that depend on the set, although it does not give splitting for them. Its hypothesis holds if acceptance implies $`h_{S,m}(x)=T(S,m)`$ for some target $T$, where $`h_{S,m}`$ is collision resistant on $D$ even against the signers. If also $V$, $x_S$ and the other single signatures determine $x_i$, except with probability $\varepsilon''\le 1/2$, then the bound passes to the summands:

```math
H(x_i\mid V)=H(x_i\mid V,(\sigma_j)_{j\ne i})\le H(x_S\mid V,A_i)+h_2(\varepsilon'')+\varepsilon''s.
```

### Linear merges are long

Could a merge be just a clever linear combination of its inputs? The trouble is that a combination which gives the right weight to the signers in only one input tends to give double weight to those in both.

To make this precise, model each signer's secrets as $b$ formal variables. The aggregate of a set $A$ of signers is $k$ linear combinations of their variables, given by a weight matrix $W_A$. A merge combines its inputs linearly. The result must give every signer a nonzero weight, and a hint of $\eta$ bits tells the verifier what the weights are.

**Theorem 4 (linear merges).** Let $F$ be a product of $\nu$ fields. For each $A\subseteq[N]$, fix a matrix $W_A$ made of blocks $W_A(i)\in F^{b\times k}$, which are zero for $i\notin A$. Fix a set $P$ of at most $2^{\eta}$ matrices, each with all $N$ blocks nonzero. Suppose that for a fraction $\varphi$ of the pairs with $A\cup B=[N]$, there are $Y,Z\in F^{k\times k}$ with $W_AY+W_BZ\in P$. Then, with $\eta'=\eta+\log_2(1/\varphi)$,

```math
\theta:=\eta'+k\log_2(2Nb)+2\ge\frac{N}{13\nu}.
```

*Proof.* Suppose not. A random pair puts each signer uniformly in $A$ only, $B$ only or both. Some one $W\in P$ is the merge on an event $\Omega$ of probability at least $2^{-\eta'}$. Project to a factor of $F$ in which the set $I$ of nonzero blocks of $W$ has $N'\ge N/\nu$ members, so that $`\theta<N'/13`$. Over an extension field with more than $N$ elements, pick a vector $r$ with $v_i=W(i)r\ne 0$ for all $i\in I$.

Let $`M_A(y)=\{i\in A\cap I:W_A(i)y=v_i\}`$ be the signers to whom the combination $y$ gives the right weight. The scalar equations that $y$ meets are those implied by at most $k$ independent ones among $Nb$, so each $A$ has at most $(2Nb)^k$ such sets. Given $A$, the set $(A\setminus B)\cap I$ is a uniform subset of $A\cap I$. So it lies in some $M_A(y)$ that misses $\theta$ or more members of $A\cap I$ with probability at most $(2Nb)^k2^{-\theta}=2^{-\eta'-2}$. The same holds for $B$. By Hoeffding's inequality, a small overlap is also rare:

```math
\Pr[|A\cap B\cap I|\le 2N'/13]\le e^{-2(7/39)^2N'}\le 2^{-N'/13}<2^{-\eta'-2}.
```

Take a pair in $\Omega$ outside these three events, and put $y=Yr$ and $z=Zr$. A signer in only one input gets its whole weight from that input, so $(A\setminus B)\cap I\subseteq M_A(y)$ and $(B\setminus A)\cap I\subseteq M_B(z)$. Each of the two sets therefore misses fewer than $\theta$ members of the overlap $A\cap B\cap I$, which has more than $2\theta$. Some $i$ lies in both, and $v_i=W_A(i)y+W_B(i)z=2v_i$ contradicts $v_i\ne 0$. ∎

So over a field, linear merges of all pairs need a hint or an aggregate that grows almost linearly with $N$. Simply listing the multiplicities ($\eta=N$, in characteristic other than 2) is within a factor of about 13 of the bound. The factor $\nu$ is needed: with $\nu=N$, weighting signer $i$ by the $`i`$th idempotent allows $k=b=1$ and $\eta=0$.

For merges of all pairs, the bound asks for a hint only when $N>13\nu(k\log_2(2Nb)+2)$. Take $k=b=10$ elements of a ring of degree 256, the size of the last sum in Section 5. The threshold [is](../../code/signing/additive-multisig-split/sizes.out) then about 4,300 signers if the ring modulo $q$ has two factors, as ours does, and 800,000 if it has 256, as in ML-DSA. For merges that are linear only over $\mathbb Z_q$, with $\nu=1$ and $k=b=2{,}560$, it is about 1.1 million.

A public key may reveal a submodule $L_i\subseteq F^b$ of combinations of its signer's variables, which a merge can then add to each column of block $i$. Read the columns of block $i$ in $F^b/L_i$, and ask that every matrix in $P$ have all $N$ blocks nonzero there, so that the verifier weighs something of each signer that the key does not reveal. In each factor of $F$ the quotient is a vector space of dimension at most $b$, and what the keys add is zero in it. So the same proof gives the same bound for these affine merges. The merge of Section 4 escapes because it rounds, which is not linear. The theorem is one about its model: the set $P$ is a hypothesis, and is not derived from correctness and unforgeability.

### Splitting gives a projective PRG

A *projective PRG*, in Definition 3.1 of [Applebaum et al.](https://eprint.iacr.org/2023/955), has a long pseudorandom output. For each set $T$ of positions, a dealer can issue a short key that reveals the bits in $T$ and leaves the rest pseudorandom. It is *robust* if this holds given keys for many sets: the distinguisher asks for keys, and is then shown the bits that no key covers, or random ones. Their game has all the sets named before setup, and ours lets each be chosen after the parameters and the earlier keys are seen. Splitting gives such a generator: sign $Q$ messages under $N$ keys, take a hard-core bit of each signature, and let the key for $T$ pack the signatures in $T$.

**Theorem 5 (projective PRGs and pairwise keys).** Let a scheme be unforgeable on $Q$ fixed messages, and have splitting $(s',\varepsilon)$ with $\varepsilon$ negligible. All sizes are in bits.

- (a) There is a projective PRG with $NQ$ output bits and parameters of size $|par|+Np+s$, secure given any number of keys for adaptively chosen sets. The key for an efficiently chosen $T$ has size $Q(s'+1)$, except with probability $Q\varepsilon$. Definition 3.1 asks further that the key for every $T$ have size $(NQ)^{1-\Omega(1)}\mathrm{poly}(\lambda)$, which holds if $\mathsf{Open}$ never errs and $Qs'$ is that small.
- (b) Let $U=GA$, $N=2A$ and $Q=\lambda G^2$, for integers $G$ and $A$. A dealer can publish $|par|+s$ bits and give each of $U$ users a key of size $2Ap+2\lambda G(s'+1)$, so that every two users derive a shared key that is pseudorandom to any coalition of the others.
- (c) If sets of $N$ pairs $(pk,m)$ with different messages also split, then one signing key gives a generator as in (a) with $Q$ output bits, parameters of size $|par|+p+s$ and keys of size $\lceil Q/N\rceil(s'+1)$.

*Proof.* The dealer makes and stores a table, with a row $i$ for each signing key, a column $\mu\in[Q]$ for each message, and one signature $\sigma_i(\mu)$ in each position. It publishes a uniform $s$-bit string $\rho$. Output bit $(i,\mu)$ is the inner product $\langle\sigma_i(\mu),\rho\rangle$.

(a) The key for $T$ holds, for each column, a flag and the pack of the signatures that $T$ covers, or their bits if $\mathsf{Open}$ would err. It depends on covered signatures only. Replace the uncovered bits by random ones, one at a time. For position $(i,\mu)$, put the challenge key in row $i$, generate the other rows, and query every $\mu'\ne\mu$. These data are classical and independent of $\rho$. For any $\rho$ they give all the other bits, and every key that does not cover $(i,\mu)$. If the distinguisher asks for a key that does cover it, we stop. This is decided before any uncovered bit is shown, and the two hybrids then coincide. So by the Goldreich–Levin theorem, rerunning the distinguisher on many $\rho$ gives a list that holds $\sigma_i(\mu)$ with noticeable probability, and $\mathsf{Ver}$ picks out a forgery.

(b) Use $A^2$ rows, and write user $x$ as $(g_x,a_x)\in[G]\times[A]$. The key shared by $`x<y`$ is the $\lambda$ bits in row $(a_x,a_y)$ and columns $(g_x,g_y,\cdot)$. User $x$ holds packs for the rows $(a_x,\cdot)$ of columns $(g_x,\cdot,\cdot)$, and the rows $(\cdot,a_x)$ of columns $(\cdot,g_x,\cdot)$. That makes fewer than $2\lambda G$ columns, and $2A-1$ rows, whose public keys it stores, so no pack covers more than $N$ keys. The dealer resamples if $\mathsf{Open}$ errs. Each position is covered only by its two users, so the argument of (a) applies.

(c) Use one row, and pack its positions $N$ at a time. ∎

Theorem 5 rules nothing out, but it shows what else a scheme with short keys would achieve. Ignore factors of $\mathrm{poly}(\lambda,\log_2NQ)$, and let $s$ and $s'$ be that small. If $par$ and the public keys are too, then (a) at $N=Q$ has keys and parameters of size $\sqrt{NQ}$. Likewise (b) at $G=A$ has user keys of size $\sqrt U$, against $U$ for storing every shared key.

## 4. A sum that splits

With more than two signers, the example of Section 1 needs more equations, and we get them by repeating its step. If each signer's samples are first weighted by its multiplier, the same step turns $\sum zk$ into $\sum z^2k$, and so on until we have a Vandermonde system.

Powers of integers would blow up the noise. So we work in a ring of degree $d$ and take the multipliers to be monomials $X^u$, which only permute coefficients and change their signs. There are just $2d$ of these, so one round splits the sum into at most $2d$ partial sums. Each secret therefore gets a *tag* of $L$ digits, with a block of samples for each, and we split by one digit after another. The tag is the hash of one more, unshifted block, so signers need not coordinate.

### Commitments and splitting

Let $R=\mathbb Z[X]/(X^d+1)$, with $d$ a power of two, and write $\Vert\cdot\Vert$ for the sup norm. Secrets have rank $r$, and so $n=rd$ coefficients. Secrets and errors come from a distribution $\chi$ on $R$ with norm at most $\beta$. For sums of up to $N\ge 2$ secrets, let $g=2N\beta+1$, and let $q\ge g^2$ be a prime with $q\equiv 5\pmod 8$. A polynomial ratio of modulus to noise is enough.

The parameters are a common random string: matrices $B_0\in R_q^{r_0\times r}$ and $B_1,\ldots,B_L\in R_q^{r\times r}$, and the key of a hash $`\tau:R_q^{r_0}\to\mathbb Z_{2d}^L`$. A signer draws a secret $k\gets\chi^r$, which we call an *atom*, and publishes the *commitment* $c=(c_0,\ldots,c_L)$, with fresh errors $e_l$:

```math
c_0=B_0k+e_0,\qquad u=\tau(c_0),\qquad c_l=(B_l+gX^{u_l}I)k+e_l.
```

An atom is *valid* for $c$ if it and all the residues $e_l$ have norm at most $\beta$. We call $c_0$ the *class* of $c$, and $u$ its tag. A malicious signer can publish several commitments in one class, and a sum counts that class once.

The rounding step $\mathsf{Dec}$ maps each coefficient of the form $ga+b$, with $|a|,|b|\le N\beta$, to $a$, and fails on any other. These $g^2$ values are distinct modulo $q$.

$\mathsf{Split}(S,K)$ takes a nonempty set $S$ of commitments and a sum $K$ with $\Vert K\Vert\le N\beta$. It puts the least commitment of each class, in some fixed order, into a set $T$, and runs these steps from $(T,P_0,l)=(T,K,1)$.

1. If $|T|=1$, output $P_0$ as the atom of that class. Otherwise, if $l>L$, fail.
2. Partition $T$ by the value $v$ of digit $u_l$ into $\varrho$ nonempty parts $T_v$. Let $C_v$ be the sum of the blocks $c_l$ over $T_v$.
3. For $j=0,\ldots,\varrho-2$, set $`P_{j+1}=\mathsf{Dec}(\sum_vX^{vj}C_v-B_lP_j)`$.
4. Solve the equations $\sum_vX^{vj}K_v=P_j$, for $`0\le j<\varrho`$, with $K_v\in R^r$ and $\Vert K_v\Vert\le N\beta$, or fail.
5. Recurse on each $(T_v,K_v,l+1)$.

At the end, even if there was only one class, $\mathsf{Split}$ checks every commitment in $S$ against the atom found for its class, and fails unless all are valid.

**Theorem 6 (the sum splits).**

- (U) Except with probability $(4\beta+1)^n((4\beta+1)/q)^{r_0d}$ over $B_0$, every class has at most one valid atom. We choose $r_0$ to make that probability at most $2^{-\lambda}$. "Under (U)" means that $B_0$ has this property, and then $K_S$ is the sum of the valid atoms of the classes of $S$.
- (S1) If $\mathsf{Split}(S,K)$ succeeds, its outputs are valid and sum to $K$.
- (S2) Under (U), let every commitment in $S$ have a valid atom, and let $S$ have at most $N$ classes, with distinct tags. Then $\mathsf{Split}(S,K_S)$ succeeds, in $|T|-1+(L+1)|S|$ matrix–vector products and $O(d|T|+L|S|)$ vector operations.
- (H) Assume decision Module-LWE with rank $r$, $r_0+Lr$ samples, and secret and errors from $\chi$. Then the parameters together with one honest commitment are pseudorandom, with no loss in advantage.

*Proof.* (U) Two valid atoms differ by some $x\ne 0$ with $`\Vert x\Vert,\Vert B_0x\Vert\le 2\beta<\sqrt{q/2}`$. A nonzero entry of $x$ is then a unit, by Corollary 1.2 of [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523), or trivially if $d=1$. So $B_0x$ is uniform for each such $x$, and a union bound finishes.

(S1) Use the equation for $j=0$, and the final check.

(S2) Let $`K_v^{*}`$ be the true partial sums, and $`P_j^{*}=\sum_vX^{vj}K_v^{*}`$. Then

```math
\sum_vX^{vj}C_v=B_lP_j^{*}+gP_{j+1}^{*}+E_j,
```

where $E_j$ is a sum of errors times monomials. Monomials preserve the norm, so $`\Vert P_{j+1}^{*}\Vert,\Vert E_j\Vert\le N\beta`$, and $\mathsf{Dec}$ returns $`P_{j+1}^{*}`$. The $X^v$ are distinct in the fraction field of $R$, so step 4 finds the $`K_v^{*}`$. Since the tags are distinct, the recursion ends within $L$ digits.

(H) Given a Module-LWE challenge in blocks $(A_l,y_l)$, set $u=\tau(y_0)$, $B_0=A_0$, $B_l=A_l-gX^{u_l}I$ and $c=y$. For real samples, $B_1,\ldots,B_L$ are uniform and independent of $(\tau,A_0,k,e)$, and $c$ is an honest commitment. For uniform $y$, they are uniform and independent of $(\tau,A_0,y)$. ∎

### Verifying and merging

Two classes with the same tag cannot be separated, yet a merge has to succeed on any accepted inputs. So we leave such classes out of the sum. This can harm an honest signer only if someone hits that signer's tag.

Let $S^\circ$ be $S$ without every class that shares its tag with another class of $S$. The verifier accepts $(S,K)$ if $\mathsf{Split}(S^\circ,K)$ succeeds, or if $S^\circ$ is empty and $K=0$. A merge splits its inputs, and adds one atom for each class of $(\bigcup S_j)^\circ$.

**Theorem 7 (merging sums).** Assume Module-LWE as in (H), and let $\tau$ be target-collision resistant, for which one-way functions suffice. Under (U), for sets and unions with at most $N$ classes:

- (i) No sum other than $`K_{S^\circ}`$ is accepted for $S$.
- (ii) A merge of accepted inputs is accepted, at any depth and for any $\tau$.
- (iii) If the classes involved have distinct tags, anyone can turn an accepted sum for $S$ into one for any subset. Accepted sums for sets with no class in common can then simply be added, without splitting.
- (iv) Given an honest commitment $c$, an attacker finds an accepted $(S,K)$ with $c\in S$ with probability at most $\alpha=\mathrm{Adv}^{\mathrm{MLWE}}+\mathrm{Adv}^{\mathrm{TCR}}+(2\beta+1)^n((2\beta+1)/q)^{r_0d}$.

*Proof.* Part (i) follows from (S1) and (U). For (ii), a class kept in the union was kept in every input that meets it, so all its commitments were checked and its atom was found. Now apply (S2). Part (iii) follows in the same way.

For (iv), if $c\in S^\circ$, then (S1) gives a valid atom for $c$. A uniform $c_0$ has one with probability at most the last term of $\alpha$, and by (H) we may take $c$ to be uniform. Otherwise $S$ holds a class that collides with $c_0$ under $\tau$. That is a target collision, since $c_0$ can be drawn before the key of $\tau$. This part does not use (U). ∎

### Signatures

A commitment can sign one fixed message, by revealing its atom. To sign a message of the signer's choice, a key holds $t$ commitments, and the message selects $a$ of them. A map $f$ from messages to $a$-element subsets of $[t]$ is *$`Q`$-cover-free* if no $f(m)$ lies in the union of $Q$ others. For a message space $M$, efficient maps exist with $`t=O_\lambda(Q^2\log_2^2|M|)`$ and $`a=O_\lambda(Q\log_2|M|)`$, by a construction of [Kumar, Rajagopalan and Sahai](https://doi.org/10.1007/3-540-48405-1_38) (CRYPTO 1999), as stated in Lemma 2 of [Hsieh, Jain and Waters](https://eprint.iacr.org/2026/2167).

Take parameters for sums of $Na$ atoms. A set of at most $N$ pairs $(pk,m)$ stands for the set $S=\bigcup pk[f(m)]$ of the commitments that they select. Its signature is $`K_{S^\circ}`$, verified and merged as above.

**Theorem 8 (bounded-use hint-free signatures).** Let $f$ be efficient and $Q$-cover-free, and make the assumptions of Theorem 7.

- Under (U), the scheme is correct, even for different messages, with $s=n\log_2(2Na\beta+1)$.
- Under (U), among $\kappa$ honest keys, it is additive with error $\kappa t\alpha$, and sets of pairs split with $s'=s$ and error $`\kappa t\,\mathrm{Adv}^{\mathrm{TCR}}`$.
- After $Q$ signing queries, an attacker finds an accepted set holding $`(pk,m^{*})`$, with $`m^{*}`$ fresh, with probability at most $t\alpha$.

*Proof.* Correctness is Theorem 7. For the second claim, plant a challenge commitment $c$ among the $\kappa t$ honest ones. Another one in its class shows a short atom for $c_0$, and another class with its tag is a target collision. If neither occurs, Theorem 7(i) gives additivity. Splitting is Theorem 7(iii), which needs only distinct tags.

For the third, plant $c$ at a uniform position $i\in[t]$ of $pk$. Some $`i^{*}\in f(m^{*})`$ lies in no queried $f(m_j)$, and $`i=i^{*}`$ with probability $1/t$. In that case we can answer every query, and the forged set holds $c$, so Theorem 7(iv) applies. ∎

**Corollary 9 (a multi-hop projective PRG).** Under the same assumptions, there is a robust projective PRG on $t$ bits that meets Definition 3.1 for every set $T$. Its parameters are $par$, $\rho$ and $t$ commitments, and the key for $T$ is $K_T$. Anyone can restrict keys to subsets and unite them, to any depth.

*Proof.* Take $a=1$, $`f(\mu)=\{\mu\}`$ and $N=Q=t$, and apply Theorem 5(c). The dealer resamples until all classes and tags are distinct. The proof of (S2) then has no need of (U), so $\mathsf{Open}$ never errs. ∎

Public keys grow as $Q^2$. In the weaker *synchronized* model, where a signer signs one message per time slot, a block of commitments for each slot makes them linear in $Q$.

Our scheme has four other limits.

- The parameters are trusted, since $B_1=0$ would expose every atom. Expanding them from a fixed seed brings in a random oracle, whose values the reductions set: the proof of (H) takes $B_l$ from its challenge, and that of Theorem 7(iv) takes the key of $\tau$. These points are fixed before the attacker starts, so [the oracle clause of the one-run lift](../../12-quantum-proofs.md#the-one-run-lift) admits quantum queries to it.
- Malicious commitments whose tags collide pass unchecked.
- A signature does not determine its key or message. Anyone can copy an honest signer's commitments into a new key, under which the same signature verifies, and a key of $t$ equal commitments has the same signature on every message.
- An atom committed under two different tags is exposed. So a signer should derive $(k,e)$ from the parameters and the index, by a pseudorandom function keyed with its seed. The bounds in Theorem 8 then gain the advantage against that function, once for each honest key.

## 5. Sizes

Take $\chi$ uniform on ternary coefficients, $d=256$, $r_0=1$ and $L=29$, so that each secret has $1+29r$ ring samples. The bound on the number of atoms fixes $q\approx g^2$. We then take the least rank whose BKZ block size reaches 624, that of ML-DSA-65's LWE instance, by the core-SVP estimate of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) for the primal attack. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out) the three instances still cost 13 to 21 bits more than ML-DSA-65's.

With ternary errors, the samples also give the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) attack about $2^{16}$ cubic equations. Linearizing needs $2^{29}$ of them or more, and Gröbner bases take over $2^{900}$ operations if the system is semi-regular, with linear algebra in quadratic time. All this sizes the Module-LWE instance alone, without the hash terms or the losses of the reductions, such as the factor $t$ for forgery. [A script](../../code/signing/additive-multisig-split/sizes.py) computes the figures.

| Atoms in a sum | Bits of $q$ | Rank $r$ | Block size | Sum | Commitment |
| --- | --- | --- | --- | --- | --- |
| $2^{10}$ | 23 | 6 | 690 | 2.1 kB | 129 kB |
| $2^{20}$ | 43 | 11 | 688 | 7.4 kB | 440 kB |
| $194\cdot 2^{10}$ | 38 | 10 | 707 | 6.0 kB | 354 kB |

The last row gives one-time signatures for 1,024 signers. A 384-bit digest of the message, whose collision resistance matches the level of ML-DSA-65, selects $a=194$ of $t=389$ commitments. Distinct digests select distinct sets, so the map is 1-cover-free on digests, and the bound on forgery in Theorem 8 gains the advantage in finding a collision. The aggregate takes 6.0 kB, where listing the signatures would take 3.4 MB with ML-DSA-65, or 0.68 MB with Falcon-512, which aims at a lower level.

[Lin et al.](https://eprint.iacr.org/2026/2054) report about 56 KiB for up to a million signers in Lemur+, a practical synchronized lattice scheme whose multi-hop aggregates need a hint. Its keys serve up to $2^{27}$ time slots, at 128-bit security. For 1,024 signers its one-time layer takes 6.9 kB of the aggregate (6.75 KiB, from their Table 5), with one-time keys of 16 kB. Against that layer, our scheme gains merging without a hint or a random oracle, and hardly a shorter aggregate.

An aggregate of unmodified ML-DSA-65 signatures needs [at least 767 bytes per signer](../../../000001-threshold-ml-dsa/ideas/walls/aggregation-bounds.md#a-bound-of-767-bytes-per-signer) if the verifier treats the hash as a random oracle and makes one query for each signer (759 bytes at $2^{64}$ queries), since it must be told the input of each signer's challenge hash, which a fresh nonce makes unpredictable. That bound does not cover our scheme. Our signatures have no nonce and no challenge, and under (U) the key and the message determine them.

The price is in the keys. Ours take 138 MB each, and the parameters take 3.5 MB. To verify or merge an aggregate of all 1,024 signers, one reads 70 GB of their commitments. A verification takes 6.2 million matrix–vector products and, with steps 3 and 4 of $\mathsf{Split}$ done directly, about 100 million vector operations. A division by a difference of two monomials takes time linear in $d$, and counts as one. With commitments this large, bounded-use keys and sums that show every summand, the scheme does none of the [jobs that curves do in Tachyon](../../01-tachyon.md), Zcash's proposed next protocol.

[A toy implementation](../../code/signing/additive-multisig-split/split_merge.py) at $d=8$ splits sums and merges overlapping ones, with distinct and with colliding tags. It also runs the two effects of a collision: commitments without atoms pass when their tags collide, and hitting an honest signer's tag gives an accepted set without its atom.

## 6. Related work

Theorem 1 combines two known ideas. Hofheinz, Reichle and Wagner observe in their Section 2 that removing a duplicate reveals that signer's signature by subtraction, and their footnote 7 discusses set-dependent weights. [Hartung et al.](https://eprint.iacr.org/2016/052) lay out sub-aggregates on a cover-free family, to tolerate faulty signatures. [Zaverucha and Stinson](https://eprint.iacr.org/2009/240) (Theorem A.3) use the same half-size subsets as we do, to find one bad signature in a batch.

The closest construction is that of Hsieh, Jain and Waters. From a projective PRG based on RSA and a cover-free family, they build $Q$-time aggregate signatures with short keys, and they too take keys apart along a prefix tree. Theorem 5(c) is a converse, from signatures to the PRG. They also introduce *multi-hop projection* and *seed union*, by which anyone can restrict and unite the RSA generator's keys. Applebaum et al. (Appendix A) already build a projective PRG from LWE in which the key for a set is the sum of its LWE secrets, and that sum opens the output bits. Ours opens the secrets themselves, so Corollary 9 gives a lattice generator with multi-hop projection and seed union. Like that of Applebaum et al., and unlike the RSA one, it has parameters that hold a block for each output bit and serve one seed.

One sum of keys opens many time-lock puzzles in the work of [Dujmovic, Garg and Malavolta](https://eprint.iacr.org/2023/1582). They too have a polynomial modulus, hashed indices and merged duplicates (Theorem 5.20, Remark 4.7 and Section 6). The shift in the proof of (H) is the one that [Applebaum, Cash, Peikert and Sahai](https://doi.org/10.1007/978-3-642-03356-8_35) (CRYPTO 2009) use for affine key-dependent messages.

[Goyal and Vaikuntanathan](https://eprint.iacr.org/2022/179) split an aggregate of one signer's RSA signatures. [Aranha, Engelmann, Kolby and Yakoubov](https://eprint.iacr.org/2022/867) want the opposite: signed sets that can be merged but never taken apart.

## 7. Open problems

Is there a many-time lattice scheme with short keys and no recursive proofs? Section 4, item (2), of [batch arguments for sets](../sets/set-batch-arguments.md) sketches a recursive one from LWE, which would beat ours only asymptotically.

How much of Section 3 holds for linear checks that are not binding, or for schemes with a joint trapdoor? Does Theorem 4 extend from its model to unforgeable schemes? For the construction, can a random oracle shorten the keys, and can it be made to withstand malicious parameters?
